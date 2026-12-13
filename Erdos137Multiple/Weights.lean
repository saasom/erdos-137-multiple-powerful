module

public import Erdos137Multiple.Granville
import Mathlib.Algebra.BigOperators.Associated

/-!
# Double counting the sum of logarithms of radicals

The contribution of any prime to the excess of twice this weight
over the log product is at most its multiplicity in n! plus one
for small primes, and at most its indicator of simple occurrence otherwise.
-/
@[expose] public section
noncomputable section
namespace Blocks
open Finset Real EffectiveGranville

/-- Number of multiples of p in the block. -/
def times (m n p : ℕ) := ((Ioc m (m+n)).filter fun x => p ∣ x).card
/-- Sum of the logarithms of the individual radicals in the block. -/
def total (m n : ℕ) := ∑ x ∈ Ioc m (m+n), log (rad x)

private theorem count_eq (m n : ℕ) :
    total m n = ∑ p ∈ (block m n).primeFactors, (times m n p:ℝ) * log p := by
  have h (p : ℕ) : (times m n p:ℝ) * log p =
      ∑ x ∈ Ioc m (m+n), if p ∣ x then log p else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [lograd, ← sum_filter]
  have hx0 := (Nat.zero_le m).trans_lt (mem_Ioc.mp hx).1
  have hxe : x.primeFactors = (block m n).primeFactors.filter (· ∣ x) := by
    ext p
    rw [mem_filter]
    exact ⟨fun hp => ⟨Nat.primeFactors_mono (dvd_prod_of_mem (fun i => i) hx)
      (pos m n).ne' hp, Nat.dvd_of_mem_primeFactors hp⟩, fun hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2, hx0.ne'⟩⟩
  rw [hxe]

private theorem hit {m n p : ℕ} (hp : p ∈ (block m n).primeFactors) :
    ∃ x ∈ Ioc m (m+n), p ∣ x := by
  exact ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff (fun x => x)).mp
    (Nat.dvd_of_mem_primeFactors hp)

theorem total_ge (m n : ℕ) : log (rad (block m n)) ≤ total m n := by
  rw [lograd, count_eq]
  refine sum_le_sum fun p hp => le_mul_of_one_le_left
    (lpos (Nat.prime_of_mem_primeFactors hp).pos) ?_
  obtain ⟨x,hx,hd⟩ := hit hp
  exact_mod_cast (show 1 ≤ times m n p from card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hd⟩⟩)

private theorem times_le (m n : ℕ) {p : ℕ} (hp : p.Prime) :
    times m n p ≤ n/p + 1 := by
  have h : times m n p ≤ (Ioc (m/p) ((m+n)/p)).card := by
    apply card_le_card_of_injOn (fun x => x/p)
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
      exact mem_Ioc.mpr ⟨(Nat.div_lt_div_right hp.ne_zero hd).mpr h₁,
        Nat.div_le_div_right h₂⟩
    · intro x hx y hy he
      change x/p = y/p at he
      exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
        ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  rw [Nat.card_Ioc] at h
  have := Nat.add_div_le_div_add_div_add_one m n p
  exact h.trans (Nat.sub_le_iff_le_add.mpr (by linarith))

private theorem count_val (m n : ℕ) {p : ℕ} (hp : p.Prime) :
    times m n p ≤ (block m n).factorization p := by
  rw [block, Nat.factorization_prod (fun x hx =>
    ((Nat.zero_le m).trans_lt (mem_Ioc.mp hx).1).ne'), Finsupp.finsetSum_apply]
  unfold times
  refine le_trans (b:=∑ _x ∈ (Ioc m (m+n)).filter (fun x => p ∣ x), (1:ℕ)) (by simp) ?_
  rw [sum_filter]
  refine sum_le_sum fun x hx => ?_
  split_ifs with hd
  · exact hp.factorization_pos_of_dvd ((Nat.zero_le m).trans_lt (mem_Ioc.mp hx).1).ne' hd
  · exact Nat.zero_le _

private theorem count_bound {m n p : ℕ} (hp : p ∈ (block m n).primeFactors) :
    2 * times m n p ≤ (block m n).factorization p + n.factorial.factorization p +
      (if p ≤ n then 1 else 0) + (if p ∈ single (block m n) then 1 else 0) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht := times_le m n hpr
  have hv := count_val m n hpr
  have hd : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hpr (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using single_le_sum (f:=fun i => n/p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)
  by_cases h : p ≤ n
  · rw [ite_eq_left h]
    omega
  rw [ite_eq_right h]
  split_ifs with h'
  · rw [Nat.div_eq_of_lt (by omega : n < p)] at ht
    omega
  · rw [Nat.div_eq_of_lt (by omega : n < p)] at ht
    have hd : p^2 ∣ block m n := by
      by_contra he
      exact h' (mem_filter.mpr ⟨hp,he⟩)
    have := (hpr.pow_dvd_iff_le_factorization (pos m n).ne').mp hd
    omega

theorem block_log (m n : ℕ) : log (block m n) ≤ n * log (m+n:ℕ) := by
  have h : block m n ≤ (m+n)^n := by rw [block_eq]; exact Nat.descFactorial_le_pow _ _
  have hl := log_le_log (by exact_mod_cast pos m n) (Nat.cast_le (α:=ℝ) |>.mpr h)
  rwa [Nat.cast_pow, log_pow] at hl

theorem upper {m n k : ℕ} (hn : 0 < n) (hk : (single (block m n)).card ≤ k) :
    2 * total m n ≤ n * log (m+n:ℕ) + n * log n + log 4 * n + k * log (m+n:ℕ) := by
  let N := block m n
  have hN : 0 < N := pos m n
  have hF : n.factorial ∣ N := by
    unfold N; rw [block_eq]; exact Nat.factorial_dvd_descFactorial _ _
  have hf : (∑ p ∈ N.primeFactors, (n.factorial.factorization p:ℝ) * log p) ≤ n * log n := by
    rw [← sum_subset (Nat.primeFactors_mono hF hN.ne') (by
      intro p hp h
      have hd : ¬ p ∣ n.factorial := fun hd => h (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, Nat.factorial_ne_zero _⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]), log_fact (Nat.factorial_pos n)]
    have he : n.factorial ≤ n^n := by
      rw [← Nat.descFactorial_self]; exact Nat.descFactorial_le_pow _ _
    have hl := log_le_log (by exact_mod_cast Nat.factorial_pos n) (Nat.cast_le (α:=ℝ) |>.mpr he)
    rwa [Nat.cast_pow, log_pow] at hl
  have hs : (∑ p ∈ N.primeFactors, if p ≤ n then log p else 0) ≤ log 4 * n := by
    rw [← sum_filter]
    exact small fun p hp => Nat.mem_primesLE.mpr
      ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have he : (∑ p ∈ N.primeFactors, if p ∈ single N then log p else 0) ≤ k * log (m+n:ℕ) := by
    rw [← sum_filter]
    refine le_trans (b:=∑ _p ∈ N.primeFactors.filter (· ∈ single N), log (m+n:ℕ)) ?_ ?_
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨x,hx,hd⟩ := hit (mem_filter.mp hp).1
      have hle := (Nat.le_of_dvd ((Nat.zero_le m).trans_lt (mem_Ioc.mp hx).1) hd).trans
        (mem_Ioc.mp hx).2
      exact log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors
        (mem_filter.mp hp).1).pos) (by exact_mod_cast hle)
    · rw [sum_const, nsmul_eq_mul]
      have hsub : N.primeFactors.filter (· ∈ single N) ⊆ single N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hsub).trans hk)
        (lpos (by omega))
  rw [count_eq, mul_sum]
  apply le_trans _ (add_le_add (add_le_add (add_le_add ((log_fact hN).le.trans
    (block_log m n)) hf) hs) he)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := count_bound hp
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hl := mul_le_mul_of_nonneg_right h' (lpos (Nat.prime_of_mem_primeFactors hp).pos)
  unfold N at *
  split_ifs at * <;> linarith

end Blocks
