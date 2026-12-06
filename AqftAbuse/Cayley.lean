/-
# The fundamental estimate behind the Cayley transform

L3 — Stone's theorem, the spectrum condition, the modular flow as a boost —
all hang off the spectral theorem for *unbounded* self-adjoint operators.  The
direct route to that needs projection-valued measures, and mathlib has **zero**
files mentioning them.

The classical route avoids them.  The Cayley transform

  `U = (A - i)(A + i)⁻¹`

sends an unbounded self-adjoint `A` to a **unitary**, where mathlib's
continuous functional calculus already works.  Nothing in mathlib builds it —
every `Cayley` there is a Cayley graph or Cayley–Hamilton — but the foundation
it rests on does exist: `LinearPMap` with adjoints, self-adjointness, closed
operators and dense domains.

This file proves the estimate that makes the transform work:

  `‖A x + i x‖² = ‖A x‖² + ‖x‖² = ‖A x - i x‖²`

for symmetric `A`.  Three things follow immediately — `A ± i` is injective, its
inverse is a contraction, and `A - i` and `A + i` have *equal* norms pointwise,
which is exactly the isometry the Cayley transform needs.

What makes this cheap is that the cross terms cancel for a purely algebraic
reason: `⟪A x, x⟫` is real by symmetry, so `re ⟪A x, i x⟫ = 0`.  No spectral
theory, no completeness, no domain analysis.  Symmetry is stated pointwise as a
hypothesis rather than taken through `LinearPMap.IsSelfAdjoint`, so the result
applies to any symmetric operator on any domain.
-/

import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace Cayley

open RCLike ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Symmetry, stated pointwise on whatever the operator's domain is. -/
def Symmetric (D : Type*) (incl : D → E) (A : D → E) : Prop :=
  ∀ x y : D, ⟪A x, incl y⟫ = ⟪incl x, A y⟫

variable {D : Type*} {incl A : D → E}

/-- **`⟪A x, x⟫` is real.**  Symmetry makes it its own conjugate. -/
theorem inner_self_conj (h : Symmetric D incl A) (x : D) :
    conj ⟪A x, incl x⟫ = ⟪A x, incl x⟫ := by
  rw [inner_conj_symm]
  exact (h x x).symm

/-- Hence its imaginary part vanishes. -/
theorem im_inner_self (h : Symmetric D incl A) (x : D) :
    (⟪A x, incl x⟫ : ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp (inner_self_conj h x)

/-- **The cross term vanishes.**  `re ⟪A x, i x⟫ = -im ⟪A x, x⟫ = 0`, which is
the whole reason the estimate below is cheap: no spectral theory, no
completeness, just symmetry. -/
theorem re_inner_smul_I (h : Symmetric D incl A) (x : D) :
    RCLike.re ⟪A x, (Complex.I • incl x)⟫ = 0 := by
  have him := im_inner_self h x
  rw [inner_smul_right]
  show (Complex.I * ⟪A x, incl x⟫).re = 0
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, him]
  ring

/-- `‖i x‖ = ‖x‖`. -/
theorem norm_smul_I (v : E) : ‖Complex.I • v‖ = ‖v‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

/-- **The fundamental estimate, `+i` side**: `‖A x + i x‖² = ‖A x‖² + ‖x‖²`. -/
theorem norm_add_I_sq (h : Symmetric D incl A) (x : D) :
    ‖A x + Complex.I • incl x‖ ^ 2 = ‖A x‖ ^ 2 + ‖incl x‖ ^ 2 := by
  rw [@norm_add_sq ℂ, re_inner_smul_I h x, norm_smul_I]
  ring

/-- **The fundamental estimate, `-i` side**: the same value.  The sign of the
cross term is irrelevant because the cross term is zero. -/
theorem norm_sub_I_sq (h : Symmetric D incl A) (x : D) :
    ‖A x - Complex.I • incl x‖ ^ 2 = ‖A x‖ ^ 2 + ‖incl x‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, re_inner_smul_I h x, norm_smul_I]
  ring

/-- **The Cayley transform is isometric.**

`‖(A - i)x‖ = ‖(A + i)x‖`, because both compute `‖A x‖² + ‖x‖²`.  This is what
makes `U = (A - i)(A + i)⁻¹` a well-defined isometry on the range of `A + i`,
and it is the step the whole Cayley route rests on. -/
theorem norm_sub_I_eq_norm_add_I (h : Symmetric D incl A) (x : D) :
    ‖A x - Complex.I • incl x‖ = ‖A x + Complex.I • incl x‖ := by
  have ha := norm_nonneg (A x - Complex.I • incl x)
  have hb := norm_nonneg (A x + Complex.I • incl x)
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, norm_sub_I_sq h x, norm_add_I_sq h x]

/-- **`A + i` is bounded below**: `‖x‖ ≤ ‖(A + i)x‖`.

So `A + i` is injective and its inverse is a contraction — and none of that
needed completeness or a closed domain. -/
theorem norm_le_norm_add_I (h : Symmetric D incl A) (x : D) :
    ‖incl x‖ ≤ ‖A x + Complex.I • incl x‖ := by
  have hsq := norm_add_I_sq h x
  nlinarith [norm_nonneg (A x), norm_nonneg (incl x),
    norm_nonneg (A x + Complex.I • incl x)]

/-- And likewise for `A - i`, by the isometry. -/
theorem norm_le_norm_sub_I (h : Symmetric D incl A) (x : D) :
    ‖incl x‖ ≤ ‖A x - Complex.I • incl x‖ := by
  rw [norm_sub_I_eq_norm_add_I h x]
  exact norm_le_norm_add_I h x

#print axioms inner_self_conj
#print axioms im_inner_self
#print axioms re_inner_smul_I
#print axioms norm_smul_I
#print axioms norm_add_I_sq
#print axioms norm_sub_I_sq
#print axioms norm_sub_I_eq_norm_add_I
#print axioms norm_le_norm_add_I
#print axioms norm_le_norm_sub_I

end Cayley
