module

public import Erdos137Multiple.Long
public import Erdos137Multiple.Binomial

/-!
# Simple prime factors of consecutive products

Statements and definitions adapted from Formal Conjectures, copyright
2025 The Formal Conjectures Authors, licensed under Apache-2.0.
-/
@[expose] public section

namespace Nat
/-- Every prime factor of n has its kth power dividing n. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
/-- Every prime factor occurs with multiplicity at least two. -/
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

namespace Erdos137
open Blocks Real EffectiveGranville Filter Finset

/-- Each fixed length at least three admits only finitely many powerful products. -/
theorem fixed_length (k : ℕ) (hk : 3 ≤ k) :
    {m : ℕ | (∏ x ∈ Finset.Ioc m (m + k), x).Powerful}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (log_grows.eventually
    (eventually_gt_atTop (2 * (k * log 2 + 2 * cost k))))
  refine (Set.finite_Iic (N+k)).subset ?_
  intro m hm
  change Nat.Powerful (block m k) at hm
  change m ≤ N+k
  by_contra! h
  have hm' : 0 < m := by omega
  have hr : 2 * log (rad (block m k)) ≤ log (block m k) := by
    rw [lograd, mul_sum, ← log_fact (pos m k)]
    refine sum_le_sum fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (hp'.pow_dvd_iff_le_factorization (pos m k).ne').mp (hm p hp)) (lpos hp'.pos)
  have hx : log (m+k:ℕ) ≤ log 2 + log m := by
    have h' := log_le_log (by positivity) (show ((m+k:ℕ):ℝ) ≤ 2*m by
      exact_mod_cast (show m+k ≤ 2*m by omega))
    rwa [log_mul (by norm_num) (by positivity)] at h'
  have hc : (3:ℝ) ≤ k := by exact_mod_cast hk
  linarith [lower hm' (k:=k) (by omega), hN m (by omega), block_log m k,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k), mul_le_mul_of_nonneg_right hc (lpos hm')]

-- Preserve the unused positive-start binder verbatim from Formal Conjectures.
set_option linter.unusedVariables false in
/-- Uniformly in the positive starting point, every sufficiently long consecutive
product has at least k distinct prime divisors of multiplicity exactly one. -/
theorem erdos_137.variants.multiple_powerful_factors (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N := by
  filter_upwards [moderate k, large k] with n ha hb
  intro m _
  exact finish (N:=block m n) (if h : (m+n)^2 < n^3 then ha m h else hb m (le_of_not_gt h))

end Erdos137
