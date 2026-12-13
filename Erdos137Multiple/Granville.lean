module

public import Erdos137Multiple.Base
public import Solution
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Consecutive linear factors, with one simple point at infinity

The fixed polynomial has degree k. Homogenizing at degree k+1 gives
slope k - 5/4, enough even for k = 3.

The definition and limit statement for Erdős 368 are adapted from Formal
Conjectures, copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/

@[expose] public section
noncomputable section
open Finset Real EffectiveGranville Filter
namespace Blocks
open Polynomial

/-- The monic polynomial with roots −1 through −k. -/
def poly (k : ℕ) : ℤ[X] := ∏ i ∈ Ioc 0 k, (X + C (i : ℤ))
/-- The additive error for the length-k polynomial at ε = 1/4. -/
def cost (k : ℕ) := ((k:ℝ)+1) * height (poly k) * granvilleCutoff (k+1) 4

private theorem value (m k : ℕ) : homEval (poly k) (k+1) m 1 = (block m k : ℤ) := by
  have h : homEval (poly k) (k+1) m 1 = (poly k).eval (m:ℤ) := by
    simp [homEval, eval_eq_sum, Polynomial.sum_def]
  rw [h, poly, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  unfold block
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Ioc_succ_top (by omega), Nat.add_succ m k, prod_Ioc_succ_top (by omega), ih]
    push_cast
    ring

theorem lower {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ((k:ℝ)-5/4) * log m < log (rad (block m k)) + cost k := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h : (poly k).IsPrimitive :=
    (monic_prod_of_monic (Ioc 0 k) (fun i => X + C (i:ℤ)) (fun i _ => monic_X_add_C (i:ℤ))).isPrimitive
  have deg : (poly k).natDegree = k := by
    rw [poly, natDegree_prod_of_monic (Ioc 0 k) (fun i => X + C (i:ℤ)) (fun i _ => monic_X_add_C (i:ℤ))]
    simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, Nat.card_Ioc, tsub_zero]
  have sep : ((poly k).map (Int.castRingHom ℚ)).Separable := by
    have he : (poly k).map (Int.castRingHom ℚ) =
        ∏ i ∈ Ioc 0 k, (X - C (-(i:ℚ))) := by simp [poly, Polynomial.map_prod]
    rw [he]
    exact separable_prod_X_sub_C_iff'.mpr fun x _ y _ hxy => by simpa using hxy
  have hv : homEval (poly k) (k+1) m 1 ≠ 0 := by
    rw [value]; exact_mod_cast (pos m k).ne'
  have hg := effective_granville_additive (poly k) (k+1) h sep (by omega) (by omega)
    (by omega) (1/4) (by norm_num) (by norm_num) m 1 isCoprime_one_right hv
  have hh : H m 1 = log m := by simp [H, max_eq_left hm']
  rw [hh, value, Int.natAbs_natCast] at hg
  norm_num at hg
  unfold cost
  linarith

theorem lograd (N : ℕ) : log (rad N) = ∑ p ∈ N.primeFactors, log p := by
  rw [rad, Nat.cast_prod, log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

end Blocks

namespace Erdos368
open Blocks

/-- The largest prime factor of $n(n+1)$. -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

theorem effective_F {n : ℕ} (hn : 1 < n) :
    3/4 * log (n-1 : ℕ) < log 4 * F n + cost 2 := by
  have h := lower (m:=n-1) (k:=2) (by omega) (by decide)
  have e : block (n-1) 2 = n*(n+1) := by
    rw [block_eq, show n-1+2 = n+1 by omega]
    simp [Nat.descFactorial, mul_comm]
  rw [e, lograd] at h
  have hs : (n*(n+1)).primeFactors ⊆ Nat.primesLE (F n) := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_maxPrimeFac h₃ h₁ h₂,h₁⟩
  norm_num at h
  linarith [small hs]

theorem erdos_368.variants.tendsto : Tendsto F atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (log_grows.eventually (eventually_ge_atTop (4/3 * (log 4 * b + cost 2))))
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  by_contra! h
  have h' : (F n:ℝ) < b := by exact_mod_cast h
  linarith [effective_F (n:=n) (by omega), hN (n-1) (by omega),
    mul_lt_mul_of_pos_left h' (log_pos (by norm_num : (1:ℝ)<4))]

end Erdos368
