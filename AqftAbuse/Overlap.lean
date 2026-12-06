/-
# Overlap weights of two orthonormal eigenbases

`klein_kernel` needs a doubly stochastic weight matrix.  For two Hermitian
matrices the weights are `c j k = ‖(Uᴴ V) j k‖²`, the squared overlaps of their
eigenbases, and double stochasticity is just unitarity read twice.

This file proves that, with no reference to eigenvalues or logarithms: the
statement is about unitary matrices alone.
-/

import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Matrix.Spectrum

namespace AqftAbuse

open Matrix Finset

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Squared-norm weights attached to a matrix. -/
noncomputable def overlap (U : Matrix n n 𝕜) (j k : n) : ℝ := ‖U j k‖ ^ 2

omit [Fintype n] [DecidableEq n] in
theorem overlap_nonneg (U : Matrix n n 𝕜) (j k : n) : 0 ≤ overlap U j k :=
  sq_nonneg _

/-- The rows of a matrix satisfying `U * Uᴴ = 1` carry unit total weight. -/
theorem sum_overlap_row {U : Matrix n n 𝕜} (hU : U * star U = 1) (j : n) :
    ∑ k, overlap U j k = 1 := by
  have h : ∑ k, U j k * star (U j k) = (1 : 𝕜) := by
    have := congrArg (fun M : Matrix n n 𝕜 => M j j) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using this
  have hcast : ((∑ k, overlap U j k : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
    push_cast [overlap]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => (RCLike.mul_conj (U j k)).symm
  exact_mod_cast hcast

/-- The columns of a matrix satisfying `Uᴴ * U = 1` carry unit total weight. -/
theorem sum_overlap_col {U : Matrix n n 𝕜} (hU : star U * U = 1) (k : n) :
    ∑ j, overlap U j k = 1 := by
  have h : ∑ j, star (U j k) * U j k = (1 : 𝕜) := by
    have := congrArg (fun M : Matrix n n 𝕜 => M k k) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using this
  have hcast : ((∑ j, overlap U j k : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
    push_cast [overlap]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (RCLike.conj_mul (U j k)).symm
  exact_mod_cast hcast

/-- **The overlap matrix of a unitary is doubly stochastic.**  This is the only
property of eigenbases that Klein's inequality uses. -/
theorem overlap_doublyStochastic {U : Matrix n n 𝕜}
    (hU₁ : U * star U = 1) (hU₂ : star U * U = 1) :
    (∀ j k, 0 ≤ overlap U j k) ∧ (∀ j, ∑ k, overlap U j k = 1) ∧
      (∀ k, ∑ j, overlap U j k = 1) :=
  ⟨overlap_nonneg U, sum_overlap_row hU₁, sum_overlap_col hU₂⟩

#print axioms sum_overlap_row
#print axioms sum_overlap_col
#print axioms overlap_doublyStochastic

end AqftAbuse
