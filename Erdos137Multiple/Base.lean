module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Logarithmic weights and counting simple prime factors
-/

@[expose] public section
noncomputable section
open Finset Real

namespace Blocks

/-- The product of the n integers immediately after m. -/
def block (m n : ℕ) := ∏ x ∈ Ioc m (m+n), x

theorem pos (m n : ℕ) : 0 < block m n :=
  prod_pos fun _ hx => (Nat.zero_le m).trans_lt (mem_Ioc.mp hx).1

/-- Prime factors of N occurring with exponent one. -/
def single (N : ℕ) := N.primeFactors.filter fun p => ¬ p ^ 2 ∣ N

theorem finish {k N : ℕ} (h : k ≤ (single N).card) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N := by
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq h
  refine ⟨P, hc, fun p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (hP hp)
  exact ⟨Nat.prime_of_mem_primeFactors h₁, Nat.dvd_of_mem_primeFactors h₁, h₂⟩

theorem lpos {n : ℕ} (h : 0 < n) : 0 ≤ log n :=
  log_nonneg (by exact_mod_cast h)

theorem small {S : Finset ℕ} {a : ℕ} (h : S ⊆ Nat.primesLE a) :
    ∑ p ∈ S, log p ≤ log 4 * a := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := a) (by positivity))
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg h fun _ hp _ => lpos (Nat.mem_primesLE.mp hp).2.pos

theorem log_fact {N : ℕ} (h : 0 < N) :
    ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * log p = log N := by
  conv => rhs; rw [Nat.prod_primeFactors_pow_factorization h.ne', Nat.cast_prod,
    log_prod (fun p hp => Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [Nat.cast_pow, log_pow]

theorem block_eq (m n : ℕ) : block m n = (m+n).descFactorial n := by
  have aux (a : ℕ) : block 0 a = a.factorial := by
    induction a with
    | zero => simp [block]
    | succ a ih =>
      simp only [block, zero_add] at *
      rw [prod_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ, mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
  conv => rhs; lhs; rw [← show m+n-n=m by omega]
  rw [Nat.factorial_mul_descFactorial (by omega), ← aux, ← aux]
  simp only [block, zero_add]
  exact prod_Ioc_consecutive _ (by omega) (by omega)

end Blocks
