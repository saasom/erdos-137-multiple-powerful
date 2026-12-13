module

public import Erdos137Multiple.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A binomial coefficient with cancellation near the center

For x = m+n use r = min(n, ⌊x/2⌋). The factorization of choose x r
has a gap (x/3,r] when x < 3r. Higher prime powers cost at most ψ-θ.
-/
@[expose] public section
noncomputable section
namespace Blocks
open Finset Real Filter

private theorem big_prime {m n x r p : ℕ} (hx : x = m+n) (hr : r = min n (x/2))
    (hs : x < n^2) (hp : p ∈ (x.choose r).primeFactors) (h : r < p) :
    p ∈ single (block m n) := by
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp
  have hrx : r ≤ x := by omega
  have hv : x < p^2 := by
    by_cases ht : n ≤ x/2
    · exact hs.trans_le (Nat.pow_le_pow_left (by omega) _)
    · have : x < 2*p := by omega
      nlinarith [hp.two_le]
  have hdiv : x.choose r ∣ block m n := by
    have he : block (x-r) r ∣ block m n := by
      unfold block
      rw [Nat.sub_add_cancel hrx, ← hx]
      exact prod_dvd_prod_of_subset _ _ _ (fun i hi => by simp only [mem_Ioc] at *; omega)
    apply dvd_trans _ he
    rw [block_eq, Nat.sub_add_cancel hrx, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, hd.trans hdiv, (pos m n).ne'⟩, fun hsq => ?_⟩
  by_cases ht : n ≤ x/2
  · have hvp := (hp.pow_dvd_iff_le_factorization (pos m n).ne').mp hsq
    rw [block_eq, ← hx, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
      Finsupp.add_apply, Nat.factorization_factorial_eq_zero_of_lt (show n < p by omega)] at hvp
    have := Nat.factorization_choose_le_one (k:=n) hv
    omega
  · have hf : block m n ∣ x.factorial := by
      rw [block_eq, ← hx, ← Nat.factorial_mul_descFactorial (show n ≤ x by omega)]
      exact dvd_mul_left _ _
    have hvp := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp (hsq.trans hf)
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hv),
      Nat.Ico_succ_singleton, sum_singleton, pow_one] at hvp
    have := (Nat.div_lt_iff_lt_mul hp.pos).mpr (show x < 2*p by omega)
    omega

private theorem log_choose {r x : ℕ} (hr : r ≤ x) :
    log (x.choose r) ≤ (∑ p ∈ (x.choose r).primeFactors, log p) + 2 * √x * log x := by
  by_cases hx : x = 0
  · subst x; simp [show r = 0 by omega, Nat.primeFactors_one]
  have h : (x.choose r).primeFactors ⊆ Nat.primesLE x := by
    intro p hp
    obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primesLE.mpr ⟨?_,hp⟩
    by_contra! h
    exact (hp.factorization_pos_of_dvd hz hd).ne'
      (Nat.factorization_choose_eq_zero_of_lt h)
  rw [← log_fact (Nat.choose_pos hr), ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx))
  rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sub_distrib]
  refine le_trans (b:=∑ p ∈ (x.choose r).primeFactors, ((Nat.log p x : ℝ) * log p - log p)) ?_ ?_
  · exact sum_le_sum fun p hp => sub_le_sub
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorization_choose_le_log)
        (lpos (Nat.prime_of_mem_primeFactors hp).pos)) le_rfl
  · refine sum_le_sum_of_subset_of_nonneg h fun p hp _ => sub_nonneg.mpr ?_
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact le_mul_of_one_le_left (lpos hp.pos)
      (by exact_mod_cast (Nat.le_log_of_pow_le hp.one_lt (by simpa using hle : p^1 ≤ x)))

private theorem ratio {r x : ℕ} (h : 5*r ≤ 2*x) :
    (5/4:ℝ)^r * r.centralBinom ≤ x.choose r := by
  have aux (i : ℕ) (hi : i ≤ r) :
      (5/4:ℝ)^i * (2*r).descFactorial i ≤ x.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        pow_succ', mul_mul_mul_comm]
      refine mul_le_mul ?_ (ih (by omega)) (by positivity) (by positivity)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      have hh : 5*(r:ℝ) ≤ 2*x := by exact_mod_cast h
      linarith [Nat.cast_nonneg (α:=ℝ) i]
  have ha := aux r le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm] at ha
  exact le_of_mul_le_mul_left ha (by exact_mod_cast Nat.factorial_pos r)

private theorem gap {x r : ℕ} (hr : 4 ≤ r) (hx : 2*r ≤ x) :
    let A := min r (x/3)
    log 4 * A + log (5/4) * r < log r + log (x.choose r) := by
  intro A
  have hl : (r:ℝ) * log 4 < log r + log r.centralBinom := by
    have hc : (4:ℝ)^r < (r:ℝ) * r.centralBinom := by
      exact_mod_cast Nat.four_pow_lt_mul_centralBinom r hr
    have := log_lt_log (by positivity) hc
    rwa [log_pow, log_mul (by positivity) (by exact_mod_cast Nat.centralBinom_ne_zero r)] at this
  have h4 : 0 < log 4 := log_pos (by norm_num)
  by_cases h : 5*r ≤ 2*x
  · have hc := log_le_log (by have := Nat.centralBinom_pos r; positivity) (ratio h)
    rw [log_mul (by positivity) (by exact_mod_cast Nat.centralBinom_ne_zero r), log_pow] at hc
    have ha : (A:ℝ) ≤ r := by exact_mod_cast min_le_left r (x/3)
    linarith [mul_le_mul_of_nonneg_left ha h4.le]
  · have ha : 6*(A:ℝ) ≤ 5*r := by exact_mod_cast (show 6*A ≤ 5*r by unfold A; omega)
    have hc := log_le_log (by exact_mod_cast Nat.centralBinom_pos r)
      (show (r.centralBinom:ℝ) ≤ x.choose r by exact_mod_cast Nat.choose_le_choose r hx)
    have hg := log_lt_log (by positivity) (by norm_num : (5/4:ℝ)^6 < 4)
    rw [log_pow] at hg
    norm_num at hg
    linarith [mul_le_mul_of_nonneg_left ha h4.le,
      mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg (α:=ℝ) r)]

private theorem estimate {m n x r k : ℕ} (hx : x = m+n) (hr : r = min n (x/2))
    (hr' : 4 ≤ r) (hs : x < n^2) (hk : (single (block m n)).card ≤ k) :
    log (5/4) * r < log r + k * log x + 2 * √x * log x := by
  let S := (x.choose r).primeFactors
  have ha : S.filter (· ≤ r) ⊆ Nat.primesLE (min r (x/3)) := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primesLE.mpr ⟨le_min hpr ?_,hp⟩
    by_contra! h
    exact (hp.factorization_pos_of_dvd hz hd).ne'
      (Nat.factorization_choose_of_lt_three_mul (by omega) hpr (by omega) (by omega))
  have hb : S.filter (¬ · ≤ r) ⊆ single (block m n) := by
    intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    exact big_prime hx hr hs hp (by omega)
  have ht : (∑ p ∈ S.filter (¬ · ≤ r), log p) ≤ k * log x := by
    calc
      _ ≤ ∑ _p ∈ S.filter (¬ · ≤ r), log x := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp,_⟩ := mem_filter.mp hp
        obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp
        apply log_le_log (by exact_mod_cast hp.pos)
        suffices p ≤ x by exact_mod_cast this
        by_contra! h
        exact (hp.factorization_pos_of_dvd hz hd).ne'
          (Nat.factorization_choose_eq_zero_of_lt h)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hb).trans hk)
          (lpos (by omega))
  have hu := log_choose (r:=r) (x:=x) (by omega)
  rw [← sum_filter_add_sum_filter_not _ (· ≤ r)] at hu
  have hg := gap hr' (x:=x) (by omega)
  dsimp only at hg
  unfold S at *
  linarith [small ha]

theorem moderate (k : ℕ) : ∀ᶠ n in atTop, ∀ m : ℕ, (m+n)^2 < n^3 →
    k ≤ (single (block m n)).card := by
  let c : ℝ := log (5/4)
  have hc : 0 < c := log_pos (by norm_num)
  have hd : 0 < 3 * (2*(k:ℝ)+5) := by positivity
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).bound (div_pos hc hd)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop 8] with n hn hn'
  intro m hm
  by_contra! hk
  let x := m+n
  let r := min n (x/2)
  have hx : n ≤ x := by unfold x; omega
  have hx' : x < n^2 := by
    by_contra! hh
    have h := Nat.pow_le_pow_left hh 2
    rw [← pow_mul] at h
    exact (hm.not_ge (le_trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 2*2)) h))
  have hr : 4 ≤ r := by unfold r; omega
  have hnr : (n:ℝ) ≤ 3*r := by exact_mod_cast (show n ≤ 3*r by unfold r; omega)
  have hh := estimate (m:=m) (n:=n) (x:=x) (r:=r) rfl rfl hr hx' hk.le
  have hxlog : log x ≤ 2*log n := by
    have := log_le_log (by positivity) (show (x:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hx'.le)
    rw [log_pow] at this
    norm_num at this
    exact this
  have hrlog : log r ≤ log n :=
    log_le_log (by positivity) (by exact_mod_cast min_le_left n (x/2))
  let t := (n:ℝ)^(1/4:ℝ)
  have ht : 1 ≤ t := one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have h4 : t^4 = (n:ℝ) := by
    unfold t
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have h3 : 1 ≤ t^3 := one_le_pow₀ ht
  have hsq : √x ≤ t^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity),
      ← pow_mul, mul_comm 3, pow_mul, h4]
    exact_mod_cast hm.le
  have hl := lpos (n:=n) (by omega)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hn
  have htn : (2*(k:ℝ)+5) * t^3 * log n ≤ c*n/3 := by
    calc
      _ ≤ (2*(k:ℝ)+5) * t^3 * (c / (3*(2*(k:ℝ)+5)) * t) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = c*t^4/3 := by field_simp
      _ = _ := by rw [h4]
  have hu := mul_le_mul hsq hxlog (lpos (n:=x) (by omega)) (by positivity)
  have hw := mul_le_mul_of_nonneg_left hxlog (Nat.cast_nonneg (α:=ℝ) k)
  have hz := mul_le_mul_of_nonneg_right h3 hl
  change c * r < _ at hh
  linarith [mul_le_mul_of_nonneg_left hnr hc.le,
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) k)]

end Blocks
