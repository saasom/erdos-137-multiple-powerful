module

public import Erdos137Multiple.Weights

/-!
# The large starting-point regime
-/
@[expose] public section
noncomputable section
namespace Blocks
open Real EffectiveGranville Filter Finset

private theorem nonneg (x : ℕ) : 0 ≤ log (rad x) := by
  rw [lograd]
  exact sum_nonneg fun p hp => lpos (Nat.prime_of_mem_primeFactors hp).pos

private theorem slices {m : ℕ} (hm : 0 < m) (q : ℕ) :
    q * (21 * log m - 2 * |cost 12|) ≤ 2 * total m (12*q) := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    have ha := lower (m:=m+12*q) (k:=12) (by omega) (by decide)
    norm_num only [Nat.cast_ofNat] at ha
    have hb := log_le_log (by exact_mod_cast hm)
      (show (m:ℝ) ≤ ((m+12*q:ℕ):ℝ) by exact_mod_cast Nat.le_add_right _ _)
    have hc := total_ge (m+12*q) 12
    have he : total m (12*(q+1)) = total m (12*q) + total (m+12*q) 12 := by
      rw [total, total, total, sum_Ioc_consecutive _ (by omega) (by omega),
        show m+12*(q+1) = m+12*q+12 by omega]
    rw [he, Nat.cast_succ]
    linarith [le_abs_self (cost 12), lpos hm]

theorem large (k : ℕ) : ∀ᶠ n in atTop, ∀ m : ℕ, n^3 ≤ (m+n)^2 →
    k ≤ (single (block m n)).card := by
  let C := 21 * log 2 + 2 * |cost 12|
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (24*(k+21)),
    log_grows.eventually (eventually_gt_atTop (24*(log 4 + C)))] with n hn hg
  intro m hm
  have hn' : 4 < n := by omega
  have hmn : n ≤ m := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show m+n ≤ 2*n by omega) 2
    nlinarith [Nat.mul_lt_mul_of_pos_right hn' (show 0 < n^2 by positivity)]
  have hm' : 0 < m := by omega
  by_contra! hk
  let q := n/12
  let L := log (m+n:ℕ)
  have hL : 0 ≤ L := lpos (by omega)
  have h₁ : L ≤ log 2 + log m := by
    have h := log_le_log (by positivity) (show ((m+n:ℕ):ℝ) ≤ 2*m by
      exact_mod_cast (show m+n ≤ 2*m by omega))
    rwa [log_mul (by norm_num) (by positivity)] at h
  have h₂ : 3 * log n ≤ 2 * L := by
    have h := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hm)
    simp only [Nat.cast_pow, log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have h₃ : 24*(log 4 + C) < L :=
    lt_of_lt_of_le hg (log_le_log (by positivity) (by exact_mod_cast Nat.le_add_left n m))
  have hs : total m (12*q) ≤ total m n :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => by
      simp only [mem_Ioc] at *
      unfold q at *
      omega) fun i _ _ => nonneg i
  have hq : (q:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 12
  have hq' : (n:ℝ) ≤ 12*q+12 := by exact_mod_cast (show n ≤ 12*q+12 by unfold q; omega)
  have hk' : 24*((k:ℝ)+21) ≤ n := by exact_mod_cast hn
  have hlow : q * (21 * L - C) ≤ 2 * total m n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
      ((slices hm' q).trans (by linarith))
    unfold C; linarith
  have hu := upper (m:=m) (n:=n) (by omega) hk.le
  change 2 * total m n ≤ n * L + n * log n + log 4 * n + k * L at hu
  have hn0 : 0 < (n:ℝ) := by positivity
  linarith only [hlow, hu, mul_le_mul_of_nonneg_right hq hC, mul_le_mul_of_nonneg_right hq' hL,
    mul_le_mul_of_nonneg_right hk' hL, mul_le_mul_of_nonneg_left h₂ hn0.le,
    mul_lt_mul_of_pos_left h₃ hn0]

end Blocks
