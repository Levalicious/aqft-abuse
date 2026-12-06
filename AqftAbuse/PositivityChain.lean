/-
# The positivity chain

One inequality, `log x ≤ x - 1`, carries:

  * classical `D(p‖q) ≥ 0` (Kullback–Leibler),
  * the operator inequality `log Δ ≤ Δ - 1`,

and the second is what Araki's relative entropy in QFT rests on:
`S_{Ψ|Φ}(𝒰) = -⟨Ψ| log Δ_{Ψ|Φ} |Ψ⟩ ≥ 0` follows from `-log Δ ≥ 1 - Δ`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace PositivityChain

/-! ## Step 1: the scalar inequality -/

/-- The root of the whole chain. -/
theorem log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

/-! ## Step 2: classical relative entropy is non-negative -/

/-- Pointwise Gibbs bound. Holds even when `p i = 0`, where the left side is `0`. -/
theorem neg_term_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    -(p * Real.log (p / q)) ≤ q - p := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · -- `p = 0`: left side is `0`, right side is `q > 0`.
    simp [← hp0, le_of_lt hq]
  · -- `p > 0`: rewrite as `p * log (q / p)` and apply the scalar bound.
    have hqp : 0 < q / p := div_pos hq hp0
    have key : Real.log (q / p) ≤ q / p - 1 := log_le_sub_one hqp
    have hswap : -(Real.log (p / q)) = Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    calc -(p * Real.log (p / q)) = p * (-(Real.log (p / q))) := by ring
      _ = p * Real.log (q / p) := by rw [hswap]
      _ ≤ p * (q / p - 1) := by
          exact mul_le_mul_of_nonneg_left key (le_of_lt hp0)
      _ = q - p := by field_simp

/-- **Relative entropy is non-negative.**  `D(p‖q) ≥ 0` for finitely supported
probability vectors, with `q` strictly positive. -/
theorem kl_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have hsum : ∑ i, -(p i * Real.log (p i / q i)) ≤ ∑ i, (q i - p i) :=
    Finset.sum_le_sum fun i _ => neg_term_le (hp i) (hq i)
  have hrhs : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hps, hqs, sub_self]
  rw [hrhs, ← neg_nonneg] at hsum
  simpa [Finset.sum_neg_distrib] using hsum

/-! ## Step 3: the operator inequality

For a strictly positive element of a C⋆-algebra the same bound lifts through the
continuous functional calculus, because `cfc` is monotone on the spectrum. -/

section Operator

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [PartialOrder A] [StarOrderedRing A]

/-- **`log Δ ≤ Δ - 1`** for a self-adjoint element whose spectrum is strictly
positive.  This is the inequality behind positivity of Araki relative entropy. -/
theorem cfc_log_le_sub_one (a : A) (hspec : ∀ x ∈ spectrum ℝ a, 0 < x)
    (ha : IsSelfAdjoint a := by cfc_tac) :
    CFC.log a ≤ a - 1 := by
  have hcont : ContinuousOn Real.log (spectrum ℝ a) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (hspec x hx)
  have hmono : cfc Real.log a ≤ cfc (fun x : ℝ => x - 1) a :=
    cfc_mono (fun x hx => log_le_sub_one (hspec x hx))
  have hrhs : cfc (fun x : ℝ => x - 1) a = a - 1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => 1) a, cfc_id' ℝ a, cfc_const_one ℝ a]
  rw [CFC.log]
  rwa [hrhs] at hmono

end Operator

/-! ## Step 4: Klein's kernel

The finite-dimensional quantum case is the classical bound summed against the
overlap weights `c j k = |⟨a j | b k⟩|²` of the two eigenbases.  Those weights
are doubly stochastic, which is the only property the argument uses — so no
matrix machinery is needed for the inequality itself. -/

/-- The Gibbs bound in the orientation Klein's inequality needs. -/
theorem term_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have := neg_term_le hp hq
  linarith

/-- **Klein's inequality, kernel form.**  For probability vectors `p`, `q` with
`q` strictly positive and any doubly stochastic weight matrix `c`,
`∑ⱼₖ cⱼₖ · pⱼ log(pⱼ/qₖ) ≥ 0`.

Taking `c j k = |⟨a j | b k⟩|²` for the eigenbases of two density matrices turns
this into `Tr ρ (log ρ - log σ) ≥ 0`, i.e. positivity of Umegaki relative
entropy — the finite-dimensional case of Araki's. -/
theorem klein_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (c : ι → κ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ k, 0 < q k) (hc : ∀ j k, 0 ≤ c j k)
    (hrow : ∀ j, ∑ k, c j k = 1) (hcol : ∀ k, ∑ j, c j k = 1)
    (hps : ∑ j, p j = 1) (hqs : ∑ k, q k = 1) :
    0 ≤ ∑ j, ∑ k, c j k * (p j * Real.log (p j / q k)) := by
  -- Pointwise: `c j k * (p j - q k) ≤ c j k * (p j * log (p j / q k))`.
  have hpt : ∀ j k, c j k * (p j - q k) ≤ c j k * (p j * Real.log (p j / q k)) :=
    fun j k => mul_le_mul_of_nonneg_left (term_ge (hp j) (hq k)) (hc j k)
  have hsum : ∑ j, ∑ k, c j k * (p j - q k)
      ≤ ∑ j, ∑ k, c j k * (p j * Real.log (p j / q k)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
  -- The left side telescopes to `0` by double stochasticity.
  have hzero : ∑ j, ∑ k, c j k * (p j - q k) = 0 := by
    have expand : ∀ j, ∑ k, c j k * (p j - q k)
        = p j * (∑ k, c j k) - ∑ k, c j k * q k := by
      intro j
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ j, ∑ k, c j k * (p j - q k)
        = ∑ j, (p j * (∑ k, c j k) - ∑ k, c j k * q k) :=
          Finset.sum_congr rfl fun j _ => expand j
      _ = (∑ j, p j) - ∑ k, (∑ j, c j k) * q k := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => by rw [hrow j, mul_one]
          · exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = 0 := by
          rw [hps]
          have : ∑ k, (∑ j, c j k) * q k = ∑ k, q k :=
            Finset.sum_congr rfl fun k _ => by rw [hcol k, one_mul]
          rw [this, hqs, sub_self]
  linarith [hsum, hzero.ge, hzero.le]

/-! ## Audit: no `sorryAx`, no extra axioms beyond mathlib's three. -/

#print axioms log_le_sub_one
#print axioms neg_term_le
#print axioms kl_nonneg
#print axioms cfc_log_le_sub_one
#print axioms term_ge
#print axioms klein_kernel

end PositivityChain
