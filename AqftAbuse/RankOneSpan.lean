/-
# Rank-one matrices span

`ModularSpectrum.lean` shows `relModular` and `logRelModular` are diagonal on
the rank-one matrices `vecMulVec w v` built from eigenvectors.  That settles
their behaviour *on those matrices* and left open whether those matrices span
— recorded there as a dimension count.  This file closes it.

The route is not the dimension count.  Work in the eigenbasis, where `σ` and
`ρ` are `diagonal`: there the joint eigenvectors are exactly the standard
matrix units `Eᵢⱼ = eᵢ eⱼᵀ`, and *those* visibly span, because
`M = ∑ᵢ ∑ⱼ Mᵢⱼ • Eᵢⱼ` is a computation rather than a theorem.  So the two
superoperators are simultaneously diagonalised, and `matrix_ext_rankOne`
upgrades "agree on a family" to "agree everywhere".

Both superoperators are additive and homogeneous (`relModular_add` and
friends), so the extensionality principle applies to them directly, with no
bundling into `LinearMap` needed.
-/

import AqftAbuse.ModularSpectrum

namespace AqftAbuse

open Matrix Finset

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ## The standard matrix units span -/

/-- The standard matrix unit `Eᵢⱼ`, as a rank-one product. -/
noncomputable def unit (i j : n) : Matrix n n 𝕜 :=
  vecMulVec (Pi.single i (1 : 𝕜)) (Pi.single j (1 : 𝕜))

omit [Fintype n] in
theorem unit_apply (i j x y : n) :
    (unit i j : Matrix n n 𝕜) x y = (if i = x then 1 else 0) * (if j = y then 1 else 0) := by
  simp [unit, vecMulVec_apply, Pi.single_apply, eq_comm]

/-- **Every matrix is a combination of the standard matrix units.**

This is the spanning fact, and it is a computation. -/
theorem matrix_eq_sum_unit (M : Matrix n n 𝕜) :
    M = ∑ i, ∑ j, M i j • (unit i j : Matrix n n 𝕜) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, unit_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp

/-! ## Extensionality: agreeing on the units is agreeing everywhere -/

/-- **Two additive homogeneous maps agreeing on the matrix units are equal.**

This is what the spanning fact buys, in the form actually needed: the
superoperators of `Modular.lean` are bare functions, and this applies to them
without bundling. -/
theorem matrix_ext_rankOne {F G : Matrix n n 𝕜 → Matrix n n 𝕜}
    (hFa : ∀ x y, F (x + y) = F x + F y) (hFs : ∀ (c : 𝕜) x, F (c • x) = c • F x)
    (hGa : ∀ x y, G (x + y) = G x + G y) (hGs : ∀ (c : 𝕜) x, G (c • x) = c • G x)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (h : ∀ i j, F (unit i j) = G (unit i j)) (M : Matrix n n 𝕜) :
    F M = G M := by
  have hFsum : ∀ (s : Finset n) (f : n → Matrix n n 𝕜),
      F (∑ a ∈ s, f a) = ∑ a ∈ s, F (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hF0
    | insert a s ha ih => rw [Finset.sum_insert ha, hFa, ih, Finset.sum_insert ha]
  have hGsum : ∀ (s : Finset n) (f : n → Matrix n n 𝕜),
      G (∑ a ∈ s, f a) = ∑ a ∈ s, G (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hG0
    | insert a s ha ih => rw [Finset.sum_insert ha, hGa, ih, Finset.sum_insert ha]
  conv_lhs => rw [matrix_eq_sum_unit M]
  conv_rhs => rw [matrix_eq_sum_unit M]
  rw [hFsum, hGsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hFsum, hGsum]
  exact Finset.sum_congr rfl fun j _ => by rw [hFs, hGs, h]

/-! ## In the eigenbasis the units are the joint eigenvectors -/

/-- A standard basis vector is an eigenvector of a diagonal matrix. -/
theorem diagonal_mulVec_basis (s : n → 𝕜) (i : n) :
    diagonal s *ᵥ Pi.single i (1 : 𝕜) = s i • Pi.single i (1 : 𝕜) := by
  rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- And a left eigenvector, on the other side. -/
theorem basis_vecMul_diagonal (t : n → 𝕜) (j : n) :
    Pi.single j (1 : 𝕜) ᵥ* diagonal t = t j • Pi.single j (1 : 𝕜) := by
  rw [Matrix.single_vecMul_diagonal, one_mul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- **`relModular` is diagonal on every matrix unit**, when `σ` and `ρ⁻¹` are
diagonal — which is the eigenbasis. -/
theorem relModular_diagonal_unit (s r : n → 𝕜) (i j : n)
    (hρ : (ρ : Matrix n n 𝕜)⁻¹ = diagonal r) :
    relModular (diagonal s) ρ (unit i j) = (s i * r j) • (unit i j : Matrix n n 𝕜) := by
  rw [unit, relModular_rankOne (diagonal_mulVec_basis s i)
    (by rw [hρ]; exact basis_vecMul_diagonal r j)]

/-- **`logRelModular` is diagonal on every matrix unit**, with the eigenvalue a
difference where `relModular`'s was a product. -/
theorem logRelModular_diagonal_unit (a b : n → 𝕜) (i j : n) :
    logRelModular (diagonal a) (diagonal b) (unit i j)
      = (a i - b j) • (unit i j : Matrix n n 𝕜) := by
  rw [unit, logRelModular_rankOne (diagonal_mulVec_basis a i)
    (basis_vecMul_diagonal b j)]

/-! ## Both superoperators satisfy the extensionality hypotheses -/

theorem relModular_add (σ ρ x y : Matrix n n 𝕜) :
    relModular σ ρ (x + y) = relModular σ ρ x + relModular σ ρ y := by
  simp [relModular, Matrix.mul_add, Matrix.add_mul]

theorem relModular_smul (σ ρ : Matrix n n 𝕜) (c : 𝕜) (y : Matrix n n 𝕜) :
    relModular σ ρ (c • y) = c • relModular σ ρ y := by
  simp [relModular]

theorem relModular_zero (σ ρ : Matrix n n 𝕜) : relModular σ ρ 0 = 0 := by
  simp [relModular]

omit [DecidableEq n] in
theorem logRelModular_add (lσ lρ x y : Matrix n n 𝕜) :
    logRelModular lσ lρ (x + y) = logRelModular lσ lρ x + logRelModular lσ lρ y := by
  simp [logRelModular, lmul, rmul, Matrix.mul_add, Matrix.add_mul]
  abel

theorem logRelModular_smul (lσ lρ : Matrix n n 𝕜) (c : 𝕜) (y : Matrix n n 𝕜) :
    logRelModular lσ lρ (c • y) = c • logRelModular lσ lρ y := by
  simp [logRelModular, lmul, rmul, smul_sub]

theorem logRelModular_zero (lσ lρ : Matrix n n 𝕜) : logRelModular lσ lρ 0 = 0 := by
  simp [logRelModular, lmul, rmul]

/-! ## The payoff -/

/-- **The eigenvalues determine the operator.**

If a map is additive and homogeneous and has the same eigenvalue on every
matrix unit as `logRelModular` does, it *is* `logRelModular` — everywhere, not
just on the units.  This is the step `ModularSpectrum.lean` was missing: with
`σ`, `ρ` in their eigenbasis the joint eigenvectors are the units, the units
span, and so the spectral data pins the superoperator down. -/
theorem logRelModular_determined_by_eigenvalues {F : Matrix n n 𝕜 → Matrix n n 𝕜}
    (hFa : ∀ x y, F (x + y) = F x + F y) (hFs : ∀ (c : 𝕜) x, F (c • x) = c • F x)
    (hF0 : F 0 = 0) (a b : n → 𝕜)
    (h : ∀ i j, F (unit i j) = (a i - b j) • (unit i j : Matrix n n 𝕜))
    (M : Matrix n n 𝕜) :
    F M = logRelModular (diagonal a) (diagonal b) M :=
  matrix_ext_rankOne hFa hFs (logRelModular_add _ _) (logRelModular_smul _ _)
    hF0 (logRelModular_zero _ _)
    (fun i j => by rw [h i j, logRelModular_diagonal_unit]) M

#print axioms unit_apply
#print axioms matrix_eq_sum_unit
#print axioms matrix_ext_rankOne
#print axioms diagonal_mulVec_basis
#print axioms basis_vecMul_diagonal
#print axioms relModular_diagonal_unit
#print axioms logRelModular_diagonal_unit
#print axioms logRelModular_determined_by_eigenvalues

end AqftAbuse
