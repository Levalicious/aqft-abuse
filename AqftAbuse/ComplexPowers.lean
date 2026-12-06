/-
# Complex powers, and the modular flow as a one-parameter group

`ModularFlow.lean` took `u`, `v` standing for `σ^{is}`, `ρ^{is}` as free
parameters, because complex powers of a positive matrix were not constructed.
This file constructs them.

mathlib's `Matrix.IsHermitian.cfc` takes `f : ℝ → ℝ`, and `CFC.rpow` gives
real powers of a positive element.  Neither reaches `x ↦ x^{it}`, which is not
real-valued.  So the missing ingredient is a **`𝕜`-valued** functional
calculus on a Hermitian matrix, built here as `hermFun` directly from the
eigendecomposition:

  `hermFun hA f = V · diag (f ∘ eigenvalues) · V†`

Its whole algebra follows from `V† V = 1` collapsing the middle of a product,
so `hermFun` is multiplicative in `f` — and that single fact gives the group
law, the unitarity, and hence the flow.

At `𝕜 = ℂ` and `f = x ↦ exp(i t log x)` this is `ρ^{it}`: unitary, with
`ρ^{is} ρ^{it} = ρ^{i(s+t)}`.  Feeding it to `flowMap` makes
`Δ^{it} y = σ^{it} y ρ^{-it}` an honest one-parameter group of automorphisms
rather than a family of unrelated conjugations.
-/

import AqftAbuse.Polar

namespace AqftAbuse

open Matrix Finset

/-! ## A `𝕜`-valued functional calculus on a Hermitian matrix -/

section Herm

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Functional calculus on a Hermitian matrix with a **`𝕜`-valued** function.

mathlib's `IsHermitian.cfc` is `ℝ`-valued, which cannot express `x ↦ x^{it}`.
This is the same construction with the codomain widened. -/
noncomputable def hermFun (hA : A.IsHermitian) (f : ℝ → 𝕜) : Matrix n n 𝕜 :=
  (hA.eigenvectorUnitary : Matrix n n 𝕜)
    * diagonal (fun i => f (hA.eigenvalues i))
    * star (hA.eigenvectorUnitary : Matrix n n 𝕜)

/-- **`hermFun` is multiplicative in `f`.**

The eigenvector unitary cancels in the middle, so the two diagonals meet and
multiply pointwise.  Every other result in this file is a corollary. -/
theorem hermFun_mul (hA : A.IsHermitian) (f g : ℝ → 𝕜) :
    hermFun hA f * hermFun hA g = hermFun hA (fun x => f x * g x) := by
  have hV : star (hA.eigenvectorUnitary : Matrix n n 𝕜)
      * (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    hA.eigenvectorUnitary.2.1
  simp only [hermFun]
  calc (hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (fun i => f (hA.eigenvalues i))
          * star (hA.eigenvectorUnitary : Matrix n n 𝕜)
        * ((hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (fun i => g (hA.eigenvalues i))
          * star (hA.eigenvectorUnitary : Matrix n n 𝕜))
      = (hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (fun i => f (hA.eigenvalues i))
          * (star (hA.eigenvectorUnitary : Matrix n n 𝕜)
              * (hA.eigenvectorUnitary : Matrix n n 𝕜))
          * diagonal (fun i => g (hA.eigenvalues i))
          * star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by noncomm_ring
    _ = (hA.eigenvectorUnitary : Matrix n n 𝕜)
          * (diagonal (fun i => f (hA.eigenvalues i))
              * diagonal (fun i => g (hA.eigenvalues i)))
          * star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
        rw [hV]; noncomm_ring
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

/-- The constant function `1` gives the identity. -/
theorem hermFun_one (hA : A.IsHermitian) : hermFun hA (fun _ => 1) = 1 := by
  rw [hermFun]
  simp only [Matrix.diagonal_one, Matrix.mul_one]
  exact hA.eigenvectorUnitary.2.2

/-- Adjoints pass to the pointwise conjugate. -/
theorem hermFun_star (hA : A.IsHermitian) (f : ℝ → 𝕜) :
    star (hermFun hA f) = hermFun hA (fun x => star (f x)) := by
  simp only [hermFun, star_mul, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  simp [Matrix.mul_assoc, Pi.star_def]

/-- **A unimodular `f` makes `hermFun hA f` unitary.** -/
theorem hermFun_mem_unitary (hA : A.IsHermitian) (f : ℝ → 𝕜)
    (hf : ∀ i, f (hA.eigenvalues i) * star (f (hA.eigenvalues i)) = 1) :
    hermFun hA f ∈ unitary (Matrix n n 𝕜) := by
  have hone : ∀ (g : ℝ → 𝕜), (∀ i, g (hA.eigenvalues i) = 1) → hermFun hA g = 1 := by
    intro g hg
    rw [hermFun]
    have : (diagonal fun i => g (hA.eigenvalues i)) = (1 : Matrix n n 𝕜) := by
      rw [← Matrix.diagonal_one]; exact congrArg _ (funext hg)
    rw [this, Matrix.mul_one]
    exact hA.eigenvectorUnitary.2.2
  constructor
  · rw [hermFun_star, hermFun_mul]
    exact hone _ fun i => by rw [← hf i]; ring
  · rw [hermFun_star, hermFun_mul]
    exact hone _ fun i => hf i

end Herm

/-! ## `ρ^{it}` -/

section Cpow

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

/-- `ρ^{it}`, via the `ℂ`-valued calculus at `x ↦ exp(i t log x)`. -/
noncomputable def cpow (hρ : ρ.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  hermFun hρ (fun x => Complex.exp ((t : ℂ) * (Real.log x : ℂ) * Complex.I))

/-- `ρ^{i·0} = 1`. -/
theorem cpow_zero (hρ : ρ.IsHermitian) : cpow hρ 0 = 1 := by
  rw [cpow]
  simpa using hermFun_one hρ

/-- **The one-parameter group law `ρ^{is} ρ^{it} = ρ^{i(s+t)}`.** -/
theorem cpow_add (hρ : ρ.IsHermitian) (s t : ℝ) :
    cpow hρ s * cpow hρ t = cpow hρ (s + t) := by
  rw [cpow, cpow, cpow, hermFun_mul]
  congr 1
  funext x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`ρ^{it}` is unitary**, because `exp(iθ)` is unimodular for real `θ`. -/
theorem cpow_mem_unitary (hρ : ρ.IsHermitian) (t : ℝ) :
    cpow hρ t ∈ unitary (Matrix n n ℂ) := by
  refine hermFun_mem_unitary hρ _ fun i => ?_
  rw [RCLike.star_def, ← Complex.exp_conj]
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ## The modular flow is a one-parameter group -/

/-- `Δ^{it} y = σ^{it} · y · ρ^{-it}`, now with the powers constructed. -/
noncomputable def modFlow (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (t : ℝ)
    (y : Matrix n n ℂ) : Matrix n n ℂ :=
  flowMap (cpow hσ t) (cpow hρ t) y

/-- **The modular flow is a one-parameter group of maps.**

`Limit_ComplexPowersNotConstructed` is what this closes: the flow results of
`ModularFlow.lean` were identities about free conjugations, and this makes
them a genuine `ℝ`-action generated by `σ` and `ρ`. -/
theorem modFlow_add (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (s t : ℝ)
    (y : Matrix n n ℂ) :
    modFlow hσ hρ s (modFlow hσ hρ t y) = modFlow hσ hρ (s + t) y := by
  rw [modFlow, modFlow, modFlow, flowMap_comp, cpow_add, cpow_add]

/-- At `t = 0` the flow is the identity. -/
theorem modFlow_zero (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (y : Matrix n n ℂ) :
    modFlow hσ hρ 0 y = y := by
  rw [modFlow, flowMap, cpow_zero, cpow_zero, inv_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **The flow on the algebra depends only on the reference**, now at the
actual complex powers rather than at free parameters.

This is `flowMap_conj_lmul` instantiated: `Δ^{it} L_a Δ^{-it} = L_{σ^{it} a σ^{-it}}`,
and the `ρ` side cancels. -/
theorem modFlow_conj_lmul (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (t : ℝ)
    (a y : Matrix n n ℂ) :
    modFlow hσ hρ t (lmul a (flowMap (cpow hσ t)⁻¹ (cpow hρ t)⁻¹ y))
      = lmul (cpow hσ t * a * (cpow hσ t)⁻¹) y := by
  refine flowMap_conj_lmul ?_ a y
  have hd : (cpow hρ t).det * (star (cpow hρ t)).det = 1 := by
    rw [← Matrix.det_mul, (cpow_mem_unitary hρ t).2, Matrix.det_one]
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, zero_mul] at hd
  exact zero_ne_one hd

#print axioms hermFun_mul
#print axioms hermFun_one
#print axioms hermFun_star
#print axioms hermFun_mem_unitary
#print axioms cpow_zero
#print axioms cpow_add
#print axioms cpow_mem_unitary
#print axioms modFlow_add
#print axioms modFlow_zero
#print axioms modFlow_conj_lmul

end Cpow

end AqftAbuse
