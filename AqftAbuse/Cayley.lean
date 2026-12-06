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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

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

/-! ## The general estimate at any non-real `z`

Everything above was done at `z = ±i`.  The argument never used anything about
`i` beyond `Re i = 0` and `Im i ≠ 0`, and here is the statement that makes that
explicit:

  `‖(A - z)x‖² = ‖(A - Re z)x‖² + (Im z)² ‖x‖²`

for symmetric `A` and **any** `z : ℂ`.  The cross term dies for the same reason
as before — `⟪A x - (Re z)·x, x⟫` is real, because `A` is symmetric and `Re z`
is — so the real and imaginary shifts simply do not interact.

Three things follow at once, and each generalises a theorem proved separately
above:

* `|Im z|·‖x‖ ≤ ‖(A - z)x‖`, so `A - z` is bounded below whenever `z` is
  non-real.  At `z = ∓i` this is `norm_le_norm_add_I`.
* `‖(A - z̄)x‖ = ‖(A - z)x‖`, since conjugation flips `Im z` and the estimate
  sees only its square.  At `z = i` this is `norm_sub_I_eq_norm_add_I`, the
  isometry the Cayley transform rests on.
* `‖(A - Re z)x‖ ≤ ‖(A - z)x‖`, the `A`-side domination.

So the `±i` pair was never two cases: it is one estimate evaluated at `z` and
`z̄`.  Migrating the surjectivity argument to general `z` is mechanical and is
*not* done here — what is done is the analytic content it would rest on. -/

/-- `⟪A x - r·x, x⟫` is real for real `r`: the shifted operator is still
symmetric. -/
theorem im_inner_sub_reSmul (h : Symmetric D incl A) (r : ℝ) (x : D) :
    (⟪A x - (r : ℂ) • incl x, incl x⟫ : ℂ).im = 0 := by
  rw [inner_sub_left, inner_smul_left, Complex.sub_im, Complex.mul_im,
    inner_self_eq_norm_sq_to_K, im_inner_self h x]
  simp [Complex.conj_ofReal, ← Complex.ofReal_pow]

/-- The cross term between a real shift and the imaginary part vanishes. -/
theorem re_inner_reSmul_imSmul (h : Symmetric D incl A) (r t : ℝ) (x : D) :
    RCLike.re ⟪A x - (r : ℂ) • incl x, ((t : ℂ) * Complex.I) • incl x⟫ = 0 := by
  have him := im_inner_sub_reSmul h r x
  rw [inner_smul_right]
  show (((t : ℂ) * Complex.I) * ⟪A x - (r : ℂ) • incl x, incl x⟫).re = 0
  rw [Complex.mul_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero]
  rw [him]
  ring

/-- **The general estimate.**  Real and imaginary shifts do not interact. -/
theorem norm_sub_smul_sq (h : Symmetric D incl A) (z : ℂ) (x : D) :
    ‖A x - z • incl x‖ ^ 2
      = ‖A x - (z.re : ℂ) • incl x‖ ^ 2 + z.im ^ 2 * ‖incl x‖ ^ 2 := by
  have hdecomp : A x - z • incl x
      = (A x - (z.re : ℂ) • incl x) - ((z.im : ℂ) * Complex.I) • incl x := by
    rw [sub_sub, ← add_smul]
    congr 2
    exact (Complex.re_add_im z).symm
  have hn : ‖((z.im : ℂ) * Complex.I) • incl x‖ = |z.im| * ‖incl x‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    simp
  rw [hdecomp, @norm_sub_sq ℂ, re_inner_reSmul_imSmul h z.re z.im x, hn]
  rw [mul_pow, sq_abs]
  ring

/-- **`A - z` is bounded below for non-real `z`.**  Generalises
`norm_le_norm_add_I`. -/
theorem abs_im_mul_norm_le (h : Symmetric D incl A) (z : ℂ) (x : D) :
    |z.im| * ‖incl x‖ ≤ ‖A x - z • incl x‖ := by
  have hsq := norm_sub_smul_sq h z x
  have h1 := norm_nonneg (A x - (z.re : ℂ) • incl x)
  have h2 := norm_nonneg (incl x)
  have h3 := norm_nonneg (A x - z • incl x)
  nlinarith [sq_abs z.im, abs_nonneg z.im]

/-- **The `A`-side domination.** -/
theorem norm_sub_reSmul_le (h : Symmetric D incl A) (z : ℂ) (x : D) :
    ‖A x - (z.re : ℂ) • incl x‖ ≤ ‖A x - z • incl x‖ := by
  have hsq := norm_sub_smul_sq h z x
  nlinarith [norm_nonneg (A x - (z.re : ℂ) • incl x), norm_nonneg (incl x),
    norm_nonneg (A x - z • incl x), sq_nonneg z.im]

/-- **The conjugate isometry.**

`‖(A - z̄)x‖ = ‖(A - z)x‖`: conjugation flips `Im z`, and the estimate sees only
its square.  At `z = i` this is exactly the isometry the Cayley transform rests
on, so the `±i` pair was never two cases. -/
theorem norm_sub_conj_smul_eq (h : Symmetric D incl A) (z : ℂ) (x : D) :
    ‖A x - (starRingEnd ℂ z) • incl x‖ = ‖A x - z • incl x‖ := by
  have ha := norm_nonneg (A x - (starRingEnd ℂ z) • incl x)
  have hb := norm_nonneg (A x - z • incl x)
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, norm_sub_smul_sq h _ x,
    norm_sub_smul_sq h z x]
  simp

#print axioms im_inner_sub_reSmul
#print axioms re_inner_reSmul_imSmul
#print axioms norm_sub_smul_sq
#print axioms abs_im_mul_norm_le
#print axioms norm_sub_reSmul_le
#print axioms norm_sub_conj_smul_eq

/-! ## Instantiation on `LinearPMap`, and where the analysis begins

Everything above is pointwise and needs no linear structure, which is why it
was cheap.  Going further does need linearity: `A + i` being *injective* (not
merely bounded below at each point) is a statement about `A(x - y)`.

`LinearPMap` supplies exactly that — `map_sub`, `map_zero`, and a `CoeFun` on
the domain submodule — so the estimate transfers with no cast fighting.

Where this stops is `A ± i` being **surjective**, and the stopping point is
honest rather than tactical.  The classical argument needs (i) `ran(A + i)`
closed, which needs `A` closed *and* `E` complete, and (ii)
`ran(A + i)^⊥ = ker(A† - i) = 0`, which needs `A† = A` and so the adjoint
domain machinery.  Step (ii) is exactly where **self-adjoint** stops meaning
**symmetric**: a merely symmetric operator can have `ran(A + i) ≠ E`, and the
dimension of the defect is its *deficiency index*.  mathlib has nothing on
deficiency indices — `deficiency` appears in one unrelated file — so that is
the next thing to build, not the next thing to invoke. -/

section PMap

variable (A : E →ₗ.[ℂ] E)

/-- Symmetry for a partially defined operator, in the form the estimate wants. -/
def PMapSymmetric : Prop := ∀ x y : A.domain, ⟪A x, (y : E)⟫ = ⟪(x : E), A y⟫

variable {A}

/-- A symmetric `LinearPMap` satisfies the pointwise `Symmetric` used above,
with the submodule inclusion as `incl`. -/
theorem pmapSymmetric_toSymmetric (h : PMapSymmetric A) :
    Symmetric A.domain (fun x : A.domain => (x : E)) (fun x : A.domain => A x) := h

/-- **The estimate, on a `LinearPMap`.** -/
theorem pmap_norm_add_I_sq (h : PMapSymmetric A) (x : A.domain) :
    ‖A x + Complex.I • (x : E)‖ ^ 2 = ‖A x‖ ^ 2 + ‖(x : E)‖ ^ 2 :=
  norm_add_I_sq (pmapSymmetric_toSymmetric h) x

theorem pmap_norm_le_norm_add_I (h : PMapSymmetric A) (x : A.domain) :
    ‖(x : E)‖ ≤ ‖A x + Complex.I • (x : E)‖ :=
  norm_le_norm_add_I (pmapSymmetric_toSymmetric h) x

/-- **`A + i` is injective.**  Here linearity finally matters: the estimate is
applied to `x - y`. -/
theorem add_I_injective (h : PMapSymmetric A) {x y : A.domain}
    (hxy : A x + Complex.I • (x : E) = A y + Complex.I • (y : E)) : x = y := by
  have hz : A (x - y) + Complex.I • ((x - y : A.domain) : E) = 0 := by
    rw [A.map_sub, Submodule.coe_sub, smul_sub]
    rw [sub_add_sub_comm, hxy, sub_self]
  have hle := pmap_norm_le_norm_add_I h (x - y)
  rw [hz, norm_zero] at hle
  have : ((x - y : A.domain) : E) = 0 := norm_le_zero_iff.mp hle
  rw [Submodule.coe_sub, sub_eq_zero] at this
  exact Subtype.ext this

/-- **`A - i` is injective** too, by the isometry. -/
theorem sub_I_injective (h : PMapSymmetric A) {x y : A.domain}
    (hxy : A x - Complex.I • (x : E) = A y - Complex.I • (y : E)) : x = y := by
  have hz : A (x - y) - Complex.I • ((x - y : A.domain) : E) = 0 := by
    rw [A.map_sub, Submodule.coe_sub, smul_sub]
    rw [sub_sub_sub_comm, hxy, sub_self]
  have hle := norm_le_norm_sub_I (pmapSymmetric_toSymmetric h) (x - y)
  rw [hz, norm_zero] at hle
  have : ((x - y : A.domain) : E) = 0 := norm_le_zero_iff.mp hle
  rw [Submodule.coe_sub, sub_eq_zero] at this
  exact Subtype.ext this

/-- **The Cayley transform, where it is defined.**

`U` sends `(A + i)x` to `(A - i)x`.  `add_I_injective` makes that a function on
`ran(A + i)` and `norm_sub_I_eq_norm_add_I` makes it an isometry.  What is *not*
available is `ran(A + i) = E`; see the discussion above. -/
theorem cayley_isometric (h : PMapSymmetric A) (x : A.domain) :
    ‖A x - Complex.I • (x : E)‖ = ‖A x + Complex.I • (x : E)‖ :=
  norm_sub_I_eq_norm_add_I (pmapSymmetric_toSymmetric h) x

/-! ## The orthogonality step

`ran(A + i) = E` splits classically into *dense* and *closed*.  Density is the
algebraic half and it is done here; closedness needs completeness and is not.

The argument: suppose `y ⊥ ran(A + i)`.  Then `⟪y, A x⟫ = -i⟪y, x⟫` for every
`x` in the domain, and since `⟪i·y, x⟫ = conj(i)⟪y, x⟫ = -i⟪y, x⟫`, the vector
`i·y` is a formal adjoint value for `y`.  Self-adjointness then puts `y` *in
the domain* with `A y = i·y`, so `(A - i)y = 0`, and the estimate kills it.

Self-adjointness is used in exactly one place and in exactly one form: anything
carrying a formal adjoint value lies in the domain, and `A` takes that value
there.  That is what `A† = A` says once the adjoint construction is unfolded.
It is stated as `PMapSelfAdjointAt` rather than derived from
`LinearPMap.IsSelfAdjoint`; the derivation is a bridge across
`A†.domain = A.domain` and is **not done here**. -/

/-- The content of `A† = A`, in the form the argument consumes: a vector with a
formal adjoint value is in the domain, and `A` attains that value on it. -/
def PMapSelfAdjointAt (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ y w : E, (∀ x : A.domain, ⟪w, (x : E)⟫ = ⟪y, A x⟫) →
    ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = w

/-- **`i·y` is a formal adjoint value for a vector orthogonal to the range.** -/
theorem formalAdjoint_of_orthogonal {y : E}
    (hy : ∀ x : A.domain, ⟪y, A x + Complex.I • (x : E)⟫ = 0) :
    ∀ x : A.domain, ⟪Complex.I • y, (x : E)⟫ = ⟪y, A x⟫ := by
  intro x
  have h := hy x
  rw [inner_add_right, inner_smul_right] at h
  rw [inner_smul_left, Complex.conj_I]
  linear_combination -h

/-- **The range of `A + i` has trivial orthogonal complement**, hence is dense.

Self-adjointness enters once, to move `y` into the domain; everything after is
the estimate from the top of the file. -/
theorem eq_zero_of_orthogonal_range (hsa : PMapSelfAdjointAt A) (h : PMapSymmetric A)
    {y : E} (hy : ∀ x : A.domain, ⟪y, A x + Complex.I • (x : E)⟫ = 0) : y = 0 := by
  obtain ⟨hmem, hval⟩ := hsa y (Complex.I • y) (formalAdjoint_of_orthogonal hy)
  have hzero : A (⟨y, hmem⟩ : A.domain)
      - Complex.I • ((⟨y, hmem⟩ : A.domain) : E) = 0 := by
    rw [hval]; simp
  have hle := norm_le_norm_sub_I (pmapSymmetric_toSymmetric h) (⟨y, hmem⟩ : A.domain)
  rw [hzero, norm_zero] at hle
  exact norm_le_zero_iff.mp hle

#print axioms formalAdjoint_of_orthogonal
#print axioms eq_zero_of_orthogonal_range

/-! ## Toward closed range: the Cauchy transfer

`ran(A + i) = E` needs *dense* (done above) and *closed*.  The closed half runs:
if `(A + i)xₙ → y` then `xₙ` is Cauchy because `A + i` is bounded below, so
`xₙ → x` by completeness, and `A xₙ → y - i x` as well; closedness of `A` then
puts `x` in the domain with `(A + i)x = y`.

Two of those steps are the estimate and are proved here — `A + i` dominates
*both* `‖x‖` and `‖A x‖`, so a Cauchy image sequence forces `xₙ` **and** `A xₙ`
Cauchy.  That is the engine; the assembly needs `E` complete and `A.IsClosed`
and is not done.

The target to aim at is `mathlib4` PR #29624's shape,
`Function.Bijective (z • LinearMap.id +ᵥ -A)` — i.e. `i ∈ A.resolventSet`.
That PR supplies `inverseLM` and the resolvent identities *given* bijectivity,
so phrasing the conclusion its way means the inverse comes for free when it
lands.  Notably its author built the scaffolding and stopped at exactly this
step too. -/

/-- `A + i` also dominates `‖A x‖`, not only `‖x‖`. -/
theorem norm_apply_le_norm_add_I (h : PMapSymmetric A) (x : A.domain) :
    ‖A x‖ ≤ ‖A x + Complex.I • (x : E)‖ := by
  have hsq := pmap_norm_add_I_sq h x
  nlinarith [norm_nonneg (A x), norm_nonneg ((x : E)),
    norm_nonneg (A x + Complex.I • (x : E))]

/-- The difference of two `(A + i)` values, rearranged. -/
theorem add_I_sub (x y : A.domain) :
    A (x - y) + Complex.I • ((x - y : A.domain) : E)
      = (A x + Complex.I • (x : E)) - (A y + Complex.I • (y : E)) := by
  rw [A.map_sub, Submodule.coe_sub, smul_sub]
  abel

/-- **The distance on the domain is dominated by the distance on the image.** -/
theorem dist_le_dist_add_I (h : PMapSymmetric A) (x y : A.domain) :
    dist ((x : E)) ((y : E))
      ≤ dist (A x + Complex.I • (x : E)) (A y + Complex.I • (y : E)) := by
  rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← add_I_sub x y]
  exact pmap_norm_le_norm_add_I h (x - y)

/-- And likewise for the `A`-values. -/
theorem dist_apply_le_dist_add_I (h : PMapSymmetric A) (x y : A.domain) :
    dist (A x) (A y)
      ≤ dist (A x + Complex.I • (x : E)) (A y + Complex.I • (y : E)) := by
  rw [dist_eq_norm, dist_eq_norm, ← A.map_sub, ← add_I_sub x y]
  exact norm_apply_le_norm_add_I h (x - y)

/-- **Cauchy transfer, on the domain.**  If the images are Cauchy so are the
points — this is where boundedness below becomes a topological statement. -/
theorem cauchySeq_of_cauchySeq_add_I (h : PMapSymmetric A) {x : ℕ → A.domain}
    (hc : CauchySeq fun n => A (x n) + Complex.I • ((x n : E))) :
    CauchySeq fun n => ((x n : E)) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  exact ⟨N, fun m hm n hn => lt_of_le_of_lt (dist_le_dist_add_I h (x m) (x n)) (hN m hm n hn)⟩

/-- **Cauchy transfer, on the values.**  The same bound gives `A xₙ` Cauchy,
which is the other half of what closedness of `A` consumes. -/
theorem cauchySeq_apply_of_cauchySeq_add_I (h : PMapSymmetric A) {x : ℕ → A.domain}
    (hc : CauchySeq fun n => A (x n) + Complex.I • ((x n : E))) :
    CauchySeq fun n => A (x n) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  exact ⟨N, fun m hm n hn =>
    lt_of_le_of_lt (dist_apply_le_dist_add_I h (x m) (x n)) (hN m hm n hn)⟩

#print axioms norm_apply_le_norm_add_I
#print axioms add_I_sub
#print axioms dist_le_dist_add_I
#print axioms dist_apply_le_dist_add_I
#print axioms cauchySeq_of_cauchySeq_add_I
#print axioms cauchySeq_apply_of_cauchySeq_add_I

/-! ## New ground: the range is closed, and `A + i` is surjective

Nothing beyond this point exists in mathlib, and an extended search found no
formalisation of it in Isabelle or Coq either.

`isClosed_rangeAddI` is the first genuinely topological proof here.  Given
`(A + i)xₙ → p`, the Cauchy transfer makes `xₙ` and `A xₙ` Cauchy, completeness
converges them to `x₀` and `v`, the pairs `(xₙ, A xₙ)` lie in the graph, and
closedness of `A` puts `(x₀, v)` there too — so `x₀` is in the domain with
`A x₀ = v` and `p = (A + i)x₀`.

`surjective_addI` then combines it with the density step: a closed submodule of
a complete space has an orthogonal projection, so trivial complement forces it
to be everything.  The range is carried as a `Submodule` rather than a `Set`
precisely so that machinery applies. -/

section Closed

variable [CompleteSpace E]

/-- `A + i` as an honest linear map on the domain. -/
noncomputable def addIMap (A : E →ₗ.[ℂ] E) : A.domain →ₗ[ℂ] E :=
  A.toFun + Complex.I • A.domain.subtype

omit [CompleteSpace E] in
@[simp] theorem addIMap_apply (x : A.domain) :
    addIMap A x = A x + Complex.I • (x : E) := rfl

/-- The range of `A + i`, as a submodule. -/
noncomputable def rangeAddI (A : E →ₗ.[ℂ] E) : Submodule ℂ E :=
  LinearMap.range (addIMap A)

/-- **The range of `A + i` is closed.**

Cauchy transfer, completeness, and closedness of the graph.  The step the whole
surjectivity argument was waiting on. -/
theorem isClosed_rangeAddI (h : PMapSymmetric A) (hcl : A.IsClosed) :
    IsClosed ((rangeAddI A : Submodule ℂ E) : Set E) := by
  have hcl' : _root_.IsClosed (A.graph : Set (E × E)) := hcl
  rw [rangeAddI, LinearMap.coe_range]
  refine IsSeqClosed.isClosed ?_
  intro y p hmem hp
  choose x hx using hmem
  have hfe : (fun n => A (x n) + Complex.I • ((x n : E))) = y := funext hx
  have hgc : CauchySeq fun n => A (x n) + Complex.I • ((x n : E)) := by
    rw [hfe]; exact hp.cauchySeq
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_cauchySeq_add_I h hgc)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_apply_of_cauchySeq_add_I h hgc)
  have hpair : Filter.Tendsto (fun n => (((x n : E)), A (x n))) Filter.atTop
      (nhds (x₀, v)) := hx₀.prodMk_nhds hv
  have hin : (x₀, v) ∈ (A.graph : Set (E × E)) :=
    hcl'.mem_of_tendsto hpair (Filter.Eventually.of_forall fun n => A.mem_graph (x n))
  obtain ⟨x₀', hcoe, hval⟩ := (A.mem_graph_iff).mp hin
  refine ⟨x₀', ?_⟩
  have hsum : Filter.Tendsto (fun n => A (x n) + Complex.I • ((x n : E))) Filter.atTop
      (nhds (v + Complex.I • x₀)) := hv.add (hx₀.const_smul Complex.I)
  rw [hfe] at hsum
  rw [addIMap_apply, hval, hcoe]
  exact tendsto_nhds_unique hsum hp

omit [CompleteSpace E] in
/-- **The range has trivial orthogonal complement**, from the density step. -/
theorem orthogonal_rangeAddI_eq_bot (hsa : PMapSelfAdjointAt A) (h : PMapSymmetric A) :
    (rangeAddI A)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  refine eq_zero_of_orthogonal_range hsa h fun x => ?_
  have hmem : addIMap A x ∈ rangeAddI A := ⟨x, rfl⟩
  simpa using (Submodule.mem_orthogonal' _ _).mp hy _ hmem

/-- **`A + i` is surjective.**

Closed plus dense.  `HasOrthogonalProjection` comes from the range being a
closed submodule of a complete space, and then trivial complement forces
`range = ⊤`. -/
theorem surjective_addI (hsa : PMapSelfAdjointAt A) (h : PMapSymmetric A)
    (hcl : A.IsClosed) :
    Function.Surjective (addIMap A) := by
  have hclosed := isClosed_rangeAddI h hcl
  have : CompleteSpace (rangeAddI A) := hclosed.completeSpace_coe
  have htop : rangeAddI A = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (orthogonal_rangeAddI_eq_bot hsa h)
  intro y
  have : y ∈ rangeAddI A := htop ▸ Submodule.mem_top
  exact this

/-- **`A + i` is bijective**, i.e. `i` lies in the resolvent set.

This is the shape mathlib4 PR #29624 wants: `Function.Bijective` of the shifted
operator is its `resolventSet` membership, so `inverseLM` and the resolvent
identities apply directly once that PR lands. -/
theorem bijective_addI (hsa : PMapSelfAdjointAt A) (h : PMapSymmetric A)
    (hcl : A.IsClosed) :
    Function.Bijective (addIMap A) := by
  refine ⟨fun a b hab => ?_, surjective_addI hsa h hcl⟩
  exact add_I_injective h (by simpa using hab)

#print axioms addIMap_apply
#print axioms isClosed_rangeAddI
#print axioms orthogonal_rangeAddI_eq_bot
#print axioms surjective_addI
#print axioms bijective_addI

/-! ### Discharging the debt

`PMapSelfAdjointAt` was an *assumed* form of `A† = A`.  It is derived here, so
everything above becomes a theorem about genuinely self-adjoint operators
rather than about operators satisfying a condition asserted to be equivalent.

The two mathlib lemmas line up exactly: `mem_adjoint_domain_of_exists` consumes
precisely the formal-adjoint hypothesis of `PMapSelfAdjointAt`, and
`adjoint_apply_eq` supplies the value.  All that was missing was transport along
`A† = A`, which is one congruence lemma closed by proof irrelevance.

This lives inside the `CompleteSpace` section because the `Star` instance on
`LinearPMap` — hence `IsSelfAdjoint` itself — requires it. -/

omit [CompleteSpace E] in
/-- Transport a value along an equality of partially defined operators. -/
private theorem apply_congr {f g : E →ₗ.[ℂ] E} (hfg : f = g) {y : E}
    (hf : y ∈ f.domain) (hg : y ∈ g.domain) : f ⟨y, hf⟩ = g ⟨y, hg⟩ := by
  subst hfg; rfl

/-- **`A† = A` gives `PMapSelfAdjointAt`.** -/
theorem pmapSelfAdjointAt_of_adjoint_eq (hd : Dense (A.domain : Set E))
    (hEq : A.adjoint = A) : PMapSelfAdjointAt A := by
  intro y w hw
  have hmem : y ∈ A.adjoint.domain := A.mem_adjoint_domain_of_exists y ⟨w, hw⟩
  have hval : A.adjoint ⟨y, hmem⟩ = w := LinearPMap.adjoint_apply_eq hd ⟨y, hmem⟩ hw
  have hdom : y ∈ A.domain := hEq ▸ hmem
  exact ⟨hdom, (apply_congr hEq hmem hdom).symm.trans hval⟩

/-- **The debt, discharged.**  A self-adjoint `LinearPMap` satisfies
`PMapSelfAdjointAt`; density comes free from `IsSelfAdjoint`. -/
theorem pmapSelfAdjointAt_of_isSelfAdjoint (hsa : IsSelfAdjoint A) :
    PMapSelfAdjointAt A :=
  pmapSelfAdjointAt_of_adjoint_eq hsa.dense_domain hsa

/-- A self-adjoint operator is symmetric, via the formal adjoint property. -/
theorem pmapSymmetric_of_isSelfAdjoint (hsa : IsSelfAdjoint A) : PMapSymmetric A := by
  intro x y
  have hEq : A.adjoint = A := hsa
  have hdom : (x : E) ∈ A.adjoint.domain := by rw [hEq]; exact x.2
  have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hsa.dense_domain
    ⟨(x : E), hdom⟩ y
  rwa [apply_congr hEq hdom x.2] at h

/-- **`A + i` is bijective for a self-adjoint closed operator.**

The unconditional statement: `i ∈ A.resolventSet` in PR #29624's sense, with no
assumed stand-in for self-adjointness. -/
theorem bijective_addI_of_isSelfAdjoint (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Function.Bijective (addIMap A) :=
  bijective_addI (pmapSelfAdjointAt_of_isSelfAdjoint hsa)
    (pmapSymmetric_of_isSelfAdjoint hsa) hcl

#print axioms pmapSelfAdjointAt_of_adjoint_eq
#print axioms pmapSelfAdjointAt_of_isSelfAdjoint
#print axioms pmapSymmetric_of_isSelfAdjoint
#print axioms bijective_addI_of_isSelfAdjoint

/-! ### The Cayley transform itself

No vendoring needed after all.  Because `addIMap` was defined as a genuine
`LinearMap` on the domain submodule rather than as a shifted `LinearPMap`,
`LinearEquiv.ofBijective` from mathlib *core* inverts it — PR #29624's
`inverseLM` would only have been necessary had the shift stayed inside
`LinearPMap`.

  `U = (A - i) ∘ (A + i)⁻¹`

and `U` is an **isometry** of `E`, directly from `‖(A - i)x‖ = ‖(A + i)x‖`:
every `y` is `(A + i)x` for a unique `x`, and `U` sends it to `(A - i)x`, which
has the same norm.

What is *not* here is surjectivity of `U`, hence unitarity.  That needs
`ran(A - i) = E`, i.e. the closed-plus-dense argument run again at `-i`.
Rather than duplicate it, the honest fix is to generalise the whole argument to
any `z` with `Im z ≠ 0`, which gives both signs at once; that refactor is noted
and not done. -/

/-- `A - i` as a linear map on the domain. -/
noncomputable def subIMap (A : E →ₗ.[ℂ] E) : A.domain →ₗ[ℂ] E :=
  A.toFun - Complex.I • A.domain.subtype

omit [CompleteSpace E] in
@[simp] theorem subIMap_apply (x : A.domain) :
    subIMap A x = A x - Complex.I • (x : E) := rfl

/-- `A + i` as a linear equivalence, from bijectivity. -/
noncomputable def addIEquiv (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    A.domain ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (addIMap A) (bijective_addI_of_isSelfAdjoint hsa hcl)

@[simp] theorem addIEquiv_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    (x : A.domain) : addIEquiv hsa hcl x = A x + Complex.I • (x : E) := rfl

/-- **The Cayley transform** `U = (A - i)(A + i)⁻¹`. -/
noncomputable def cayley (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) : E →ₗ[ℂ] E :=
  (subIMap A).comp (addIEquiv hsa hcl).symm.toLinearMap

/-- **The defining property**: `U (A + i)x = (A - i)x`. -/
theorem cayley_addIMap (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (x : A.domain) :
    cayley hsa hcl (A x + Complex.I • (x : E)) = A x - Complex.I • (x : E) := by
  have h : (addIEquiv hsa hcl).symm (A x + Complex.I • (x : E)) = x := by
    rw [← addIEquiv_apply hsa hcl x, LinearEquiv.symm_apply_apply]
  simp only [cayley, LinearMap.comp_apply, LinearEquiv.coe_coe, h, subIMap_apply]

/-- **The Cayley transform is an isometry.** -/
theorem norm_cayley (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    ‖cayley hsa hcl y‖ = ‖y‖ := by
  set x := (addIEquiv hsa hcl).symm y with hx
  have hy : A x + Complex.I • (x : E) = y := by
    rw [← addIEquiv_apply hsa hcl x, hx, LinearEquiv.apply_symm_apply]
  rw [← hy, cayley_addIMap hsa hcl x]
  exact cayley_isometric (pmapSymmetric_of_isSelfAdjoint hsa) x

/-- Packaged as a `LinearIsometry`. -/
noncomputable def cayleyIsometry (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    E →ₗᵢ[ℂ] E where
  toLinearMap := cayley hsa hcl
  norm_map' := norm_cayley hsa hcl

/-- Hence `U` is injective. -/
theorem cayley_injective (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Function.Injective (cayley hsa hcl) :=
  (cayleyIsometry hsa hcl).injective

#print axioms subIMap_apply
#print axioms cayley_addIMap
#print axioms norm_cayley
#print axioms cayley_injective

/-! ### Migration to general `z`, and unitarity

Everything from the Cauchy transfer through bijectivity, restated at any `z`
with `Im z ≠ 0`.  Two simplifications fall out of doing it generally rather
than twice:

* the `A`-side Cauchy sequence needs no second estimate — `A x = (A - z)x + z·x`
  is a sum of two Cauchy sequences;
* the orthogonality step lands on `A y = z̄·y`, so it is the bound **at `z̄`**
  that finishes it.  At `z = ∓i` that is why the two signs kept appearing
  together.

Surjectivity at `z = i` is exactly what the Cayley transform was missing, so
`U` becomes unitary. -/

/-- `A - z` as a linear map on the domain. -/
noncomputable def subZMap (A : E →ₗ.[ℂ] E) (z : ℂ) : A.domain →ₗ[ℂ] E :=
  A.toFun - z • A.domain.subtype

omit [CompleteSpace E] in
@[simp] theorem subZMap_apply (z : ℂ) (x : A.domain) :
    subZMap A z x = A x - z • (x : E) := rfl

/-- Its range, as a submodule. -/
noncomputable def rangeSubZ (A : E →ₗ.[ℂ] E) (z : ℂ) : Submodule ℂ E :=
  LinearMap.range (subZMap A z)

omit [CompleteSpace E] in
/-- **Cauchy transfer at general `z`.** -/
theorem cauchySeq_of_cauchySeq_subZ (h : PMapSymmetric A) {z : ℂ} (hz : z.im ≠ 0)
    {x : ℕ → A.domain} (hc : CauchySeq fun n => subZMap A z (x n)) :
    CauchySeq fun n => ((x n : E)) := by
  have hcpos : 0 < |z.im| := abs_pos.mpr hz
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε * |z.im|) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hb := abs_im_mul_norm_le (pmapSymmetric_toSymmetric h) z (x m - x n)
  have hthis := hN m hm n hn
  rw [dist_eq_norm, ← map_sub] at hthis
  rw [dist_eq_norm, ← Submodule.coe_sub]
  simp only [subZMap_apply] at hb hthis
  nlinarith [hb, hthis, hcpos]

omit [CompleteSpace E] in
/-- And on the values — no second estimate, since `A x = (A - z)x + z·x`. -/
theorem cauchySeq_apply_of_cauchySeq_subZ (h : PMapSymmetric A) {z : ℂ} (hz : z.im ≠ 0)
    {x : ℕ → A.domain} (hc : CauchySeq fun n => subZMap A z (x n)) :
    CauchySeq fun n => A (x n) := by
  have hxc := cauchySeq_of_cauchySeq_subZ h hz hc
  have hsplit : (fun n => A (x n))
      = fun n => subZMap A z (x n) + z • ((x n : E)) := by
    funext n; simp
  rw [hsplit]
  exact hc.add ((uniformContinuous_const_smul z).comp_cauchySeq hxc)

/-- **The range of `A - z` is closed.** -/
theorem isClosed_rangeSubZ (h : PMapSymmetric A) (hcl : A.IsClosed) {z : ℂ}
    (hz : z.im ≠ 0) : IsClosed ((rangeSubZ A z : Submodule ℂ E) : Set E) := by
  have hcl' : _root_.IsClosed (A.graph : Set (E × E)) := hcl
  rw [rangeSubZ, LinearMap.coe_range]
  refine IsSeqClosed.isClosed ?_
  intro y p hmem hp
  choose x hx using hmem
  have hfe : (fun n => subZMap A z (x n)) = y := funext hx
  have hgc : CauchySeq fun n => subZMap A z (x n) := by rw [hfe]; exact hp.cauchySeq
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_cauchySeq_subZ h hz hgc)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_apply_of_cauchySeq_subZ h hz hgc)
  have hin : (x₀, v) ∈ (A.graph : Set (E × E)) :=
    hcl'.mem_of_tendsto (hx₀.prodMk_nhds hv)
      (Filter.Eventually.of_forall fun n => A.mem_graph (x n))
  obtain ⟨x₀', hcoe, hval⟩ := (A.mem_graph_iff).mp hin
  refine ⟨x₀', ?_⟩
  have hsum : Filter.Tendsto (fun n => subZMap A z (x n)) Filter.atTop
      (nhds (v - z • x₀)) := by simpa using hv.sub (hx₀.const_smul z)
  rw [hfe] at hsum
  rw [subZMap_apply, hval, hcoe]
  exact tendsto_nhds_unique hsum hp

omit [CompleteSpace E] in
/-- **Trivial orthogonal complement at general `z`.**

The formal adjoint value is `z̄·y`, so it is the bound at `z̄` that closes it —
which is why the two signs always travelled together. -/
theorem eq_zero_of_orthogonal_rangeSubZ (hsa : PMapSelfAdjointAt A)
    (h : PMapSymmetric A) {z : ℂ} (hz : z.im ≠ 0) {y : E}
    (hy : ∀ x : A.domain, ⟪y, A x - z • (x : E)⟫ = 0) : y = 0 := by
  have hw : ∀ x : A.domain, ⟪(starRingEnd ℂ z) • y, (x : E)⟫ = ⟪y, A x⟫ := by
    intro x
    have hx := hy x
    rw [inner_sub_right, inner_smul_right] at hx
    rw [inner_smul_left, starRingEnd_self_apply]
    linear_combination -hx
  obtain ⟨hmem, hval⟩ := hsa y ((starRingEnd ℂ z) • y) hw
  have hzero : A (⟨y, hmem⟩ : A.domain)
      - (starRingEnd ℂ z) • ((⟨y, hmem⟩ : A.domain) : E) = 0 := by
    rw [hval]; simp
  have hb := abs_im_mul_norm_le (pmapSymmetric_toSymmetric h) (starRingEnd ℂ z)
    (⟨y, hmem⟩ : A.domain)
  rw [hzero, norm_zero] at hb
  have hcpos : 0 < |(starRingEnd ℂ z).im| := by
    simp only [Complex.conj_im, abs_neg]
    exact abs_pos.mpr hz
  have hle : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
  simpa using norm_le_zero_iff.mp hle

/-- **`A - z` is bijective for non-real `z`.** -/
theorem bijective_subZ (hsa : PMapSelfAdjointAt A) (h : PMapSymmetric A)
    (hcl : A.IsClosed) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Bijective (subZMap A z) := by
  have hclosed := isClosed_rangeSubZ h hcl hz
  have : CompleteSpace (rangeSubZ A z) := hclosed.completeSpace_coe
  have hperp : (rangeSubZ A z)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    refine eq_zero_of_orthogonal_rangeSubZ hsa h hz fun x => ?_
    simpa using (Submodule.mem_orthogonal' _ _).mp hw _ ⟨x, rfl⟩
  have htop : rangeSubZ A z = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hperp
  constructor
  · intro a b hab
    have hb := abs_im_mul_norm_le (pmapSymmetric_toSymmetric h) z (a - b)
    have hz0 : subZMap A z (a - b) = 0 := by rw [map_sub, hab, sub_self]
    simp only [subZMap_apply] at hb hz0
    rw [hz0, norm_zero] at hb
    have hcpos : 0 < |z.im| := abs_pos.mpr hz
    have hle : ‖((a - b : A.domain) : E)‖ ≤ 0 := by
      nlinarith [norm_nonneg (((a - b : A.domain) : E))]
    rw [Submodule.coe_sub] at hle
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hle))
  · intro w
    have hm : w ∈ rangeSubZ A z := htop ▸ Submodule.mem_top
    exact hm

/-- **The Cayley transform is surjective**, from bijectivity at `z = i`. -/
theorem cayley_surjective (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Function.Surjective (cayley hsa hcl) := by
  intro w
  obtain ⟨x, hx⟩ := (bijective_subZ (pmapSelfAdjointAt_of_isSelfAdjoint hsa)
    (pmapSymmetric_of_isSelfAdjoint hsa) hcl (z := Complex.I) (by simp)).2 w
  refine ⟨A x + Complex.I • (x : E), ?_⟩
  rw [cayley_addIMap hsa hcl x]
  simpa using hx

/-- **`U` is unitary**: an isometric bijection of `E`. -/
theorem cayley_bijective (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Function.Bijective (cayley hsa hcl) :=
  ⟨cayley_injective hsa hcl, cayley_surjective hsa hcl⟩

#print axioms subZMap_apply
#print axioms cauchySeq_of_cauchySeq_subZ
#print axioms isClosed_rangeSubZ
#print axioms eq_zero_of_orthogonal_rangeSubZ
#print axioms bijective_subZ
#print axioms cayley_surjective
#print axioms cayley_bijective

/-! ### Into the C⋆-algebra: `U` as a unitary element

This is the first point in the whole development where mathlib's machinery is
*consumed* rather than built toward.  `LinearIsometryEquiv.ofSurjective`
packages `U` as an isometric equivalence, and `Unitary.linearIsometryEquiv`
carries that to a genuine unitary element of the C⋆-algebra `E →L[ℂ] E` — where
the continuous functional calculus lives.

`cayley_eq_self_imp_zero` is the condition the *inverse* transform needs.  The
pullback `A = i(1 + U)(1 - U)⁻¹` requires `1 - U` to be injective, equivalently
`1 ∉` the point spectrum of `U`; and it is, because `U y = y` forces
`(A - i)x = (A + i)x`, i.e. `2i·x = 0`. -/

/-- `U` as a linear isometry equivalence. -/
noncomputable def cayleyEquiv (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective (cayleyIsometry hsa hcl) (cayley_surjective hsa hcl)

@[simp] theorem cayleyEquiv_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    cayleyEquiv hsa hcl y = cayley hsa hcl y := by
  simp [cayleyEquiv]
  rfl

/-- **`U` as a unitary element of `E →L[ℂ] E`.**

The handover point: the continuous functional calculus applies to this. -/
noncomputable def cayleyUnitary (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    unitary (E →L[ℂ] E) :=
  Unitary.linearIsometryEquiv.symm (cayleyEquiv hsa hcl)

/-- Being unitary, it is normal — which is the hypothesis the `ℂ`-valued
continuous functional calculus actually asks for. -/
theorem cayleyUnitary_isStarNormal (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    IsStarNormal ((cayleyUnitary hsa hcl : E →L[ℂ] E)) := by
  refine ⟨?_⟩
  show star (cayleyUnitary hsa hcl : E →L[ℂ] E) * _ = _ * star _
  rw [(cayleyUnitary hsa hcl).2.1, (cayleyUnitary hsa hcl).2.2]

/-- **`1` is not an eigenvalue of `U`.**

`U y = y` forces `(A - i)x = (A + i)x`, hence `2i·x = 0`.  This is exactly the
condition under which the inverse transform `A = i(1 + U)(1 - U)⁻¹` is defined,
so it is the next thing the pullback will consume. -/
theorem cayley_eq_self_imp_zero (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {y : E} (hfix : cayley hsa hcl y = y) : y = 0 := by
  obtain ⟨x, hx⟩ := (bijective_addI_of_isSelfAdjoint hsa hcl).2 y
  have hy : A x + Complex.I • (x : E) = y := hx
  have hUy : A x - Complex.I • (x : E) = y := by
    rw [← cayley_addIMap hsa hcl x, hy]; exact hfix
  have h : A x + Complex.I • (x : E) = A x - Complex.I • (x : E) := hy.trans hUy.symm
  have hsum : Complex.I • (x : E) + Complex.I • (x : E) = 0 := by
    have hv : (A x + Complex.I • (x : E)) - (A x - Complex.I • (x : E)) = 0 := by
      rw [h, sub_self]
    have hab : (A x + Complex.I • (x : E)) - (A x - Complex.I • (x : E))
        = Complex.I • (x : E) + Complex.I • (x : E) := by abel
    rw [← hab]; exact hv
  have hzero : (2 : ℂ) • (Complex.I • (x : E)) = 0 := by
    rw [two_smul]; exact hsum
  have hIx : Complex.I • (x : E) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left two_ne_zero
  have hx0 : (x : E) = 0 :=
    (smul_eq_zero.mp hIx).resolve_left Complex.I_ne_zero
  have hxz : x = 0 := Subtype.ext (by simpa using hx0)
  rw [← hy, hxz]
  simp

#print axioms cayleyEquiv_apply
#print axioms cayleyUnitary_isStarNormal
#print axioms cayley_eq_self_imp_zero

/-! ### The pullback: recovering `A` from `U`

The inverse Cayley transform is usually written `A = i(1 + U)(1 - U)⁻¹`, and
the obvious worry is that `z ↦ i(1+z)/(1-z)` is **unbounded near `z = 1`**, so
feeding it to a functional calculus would need the unbounded theory this whole
file exists to avoid.

It does not.  Multiplying through by `(1 - U)` gives an *identity*:

  `A (y - U y) = i (y + U y)`   for every `y : E`

with no inverse and no unbounded function anywhere.  Setting `y = (A + i)x`,

  `(1 - U)y = 2i·x`   and   `(1 + U)y = 2·A x`

so both sides are `2i·A x` and the content is linearity.  **The pullback is
algebraic.**

The analytic difficulty has not vanished — it has moved somewhere honest.
`1 - U` is injective (`cayley_eq_self_imp_zero`) but *not* surjective: its
range is exactly `A`'s domain, dense and proper.  That is what "unbounded near
`z = 1`" means operationally, and stated this way it costs nothing, because the
identity only ever applies `A` to vectors already in the range. -/

/-- With `y = (A + i)x`, the two Cayley combinations are `2i·x` and `2·A x`. -/
theorem cayley_combinations (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    ∃ x : A.domain,
      y - cayley hsa hcl y = (2 * Complex.I) • (x : E) ∧
      y + cayley hsa hcl y = (2 : ℂ) • A x := by
  obtain ⟨x, hx⟩ := (bijective_addI_of_isSelfAdjoint hsa hcl).2 y
  have hy : A x + Complex.I • (x : E) = y := hx
  have hU : cayley hsa hcl y = A x - Complex.I • (x : E) := by
    rw [← hy]; exact cayley_addIMap hsa hcl x
  refine ⟨x, ?_, ?_⟩
  · rw [hU, ← hy, two_mul, add_smul]; abel
  · rw [hU, ← hy, two_smul]; abel

/-- **`(1 - U)` lands in the domain of `A`.**

Its range is exactly `A.domain` — dense and proper, which is the operational
content of the pullback function blowing up at `z = 1`. -/
theorem sub_cayley_mem_domain (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    y - cayley hsa hcl y ∈ A.domain := by
  obtain ⟨x, hx, -⟩ := cayley_combinations hsa hcl y
  rw [hx]
  exact Submodule.smul_mem _ _ x.2

/-- **The pullback identity.**

`A (y - U y) = i (y + U y)`, for every `y`.  This is `A = i(1 + U)(1 - U)⁻¹`
with the inverse cleared, so no unbounded function is ever applied to `U`. -/
theorem apply_sub_cayley (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    A ⟨y - cayley hsa hcl y, sub_cayley_mem_domain hsa hcl y⟩
      = Complex.I • (y + cayley hsa hcl y) := by
  obtain ⟨x, hx, hs⟩ := cayley_combinations hsa hcl y
  have hsub : (⟨y - cayley hsa hcl y, sub_cayley_mem_domain hsa hcl y⟩ : A.domain)
      = (2 * Complex.I) • x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    exact hx
  rw [hsub]
  show A.toFun ((2 * Complex.I) • x) = Complex.I • (y + cayley hsa hcl y)
  rw [map_smul, hs, smul_smul]
  congr 1
  ring

#print axioms cayley_combinations
#print axioms sub_cayley_mem_domain
#print axioms apply_sub_cayley

/-! ### `range (1 - U)` is exactly the domain

The sharp form of the previous section's observation.  `sub_cayley_mem_domain`
gave one inclusion; the other is as easy, since `v ∈ A.domain` is hit by
`y = (A + i)((2i)⁻¹·v)`.

The consequence is the whole story about `z = 1`.  `1 - U` is surjective
**exactly** when `A.domain = ⊤` — that is, exactly when `A` is everywhere
defined.  For a genuinely unbounded `A` the range is dense and proper, `1` sits
in the spectrum of `U`, and a function pulled back along `z ↦ i(1+z)/(1-z)`
must extend continuously there to be fed to `cfc`.

Which pins down the calculus available for free: `f(A) := g(U)` with
`g = f ∘ (inverse Cayley)` requires `f` to have the SAME limit at `+∞` and
`-∞` — see the resolvent section below, which corrects this.  `f = id` recovers `A` itself and fails,
correctly, since `A` is unbounded.  Nothing here fakes the unbounded calculus;
the boundary is where the mathematics puts it. -/

theorem exists_sub_cayley_eq (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {v : E} (hv : v ∈ A.domain) : ∃ y : E, y - cayley hsa hcl y = v := by
  set x : A.domain := ((2 * Complex.I)⁻¹ : ℂ) • (⟨v, hv⟩ : A.domain) with hxdef
  refine ⟨A x + Complex.I • (x : E), ?_⟩
  rw [cayley_addIMap hsa hcl x]
  have halg : (A x + Complex.I • (x : E)) - (A x - Complex.I • (x : E))
      = (2 * Complex.I) • (x : E) := by rw [two_mul, add_smul]; abel
  rw [halg, hxdef]
  have h2 : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  simp only [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- **`range (1 - U) = A.domain`.** -/
theorem range_sub_cayley (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Set.range (fun y => y - cayley hsa hcl y) = (A.domain : Set E) := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    exact sub_cayley_mem_domain hsa hcl y
  · intro hv
    exact exists_sub_cayley_eq hsa hcl hv

/-- **`1 - U` is surjective exactly when `A` is everywhere defined.**

So for a genuinely unbounded `A` it is not, which is precisely why `1` lies in
the spectrum of `U` and why only the bounded calculus pulls back. -/
theorem sub_cayley_surjective_iff (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) :
    Function.Surjective (fun y => y - cayley hsa hcl y) ↔ A.domain = ⊤ := by
  rw [← Set.range_eq_univ, range_sub_cayley hsa hcl]
  constructor
  · intro h
    apply SetLike.coe_injective
    rw [h]
    simp
  · intro h
    rw [h]
    simp

#print axioms exists_sub_cayley_eq
#print axioms range_sub_cayley
#print axioms sub_cayley_surjective_iff

/-! ### The bounded functional calculus, and that it commutes with `A`

`cfc` applies to `cayleyUnitary` directly, so the *definition* is immediate.
The content is the relation to `A`, and it is exactly the operational form of
the spectral theorem:

  **every `cfc g U` preserves `A.domain` and commutes with `A` there.**

The proof needs only three things already in hand.  `Commute.cfc` gives
`Commute (cfc g U) U` — its second hypothesis, `Commute (star U) U`, is
`IsStarNormal`, which `cayleyUnitary_isStarNormal` supplies.  Then
`range_sub_cayley` writes any `v ∈ A.domain` as `y - U y`, and pushing `T`
through gives `T v = T y - U (T y)`, again of that form.  Finally
`apply_sub_cayley` evaluates `A` on both, and the two sides agree because `T`
commutes with `U` and is linear.

No continuity side condition appears, because `g` is never required to be a
pullback of anything — the theorem holds for *every* `g`.  Constructing `g`
from an `f` on `ℝ` is the step that needs the limit at `z = 1`, and it is still
not done. -/

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-- The bounded functional calculus of `A`, as `cfc` of its Cayley unitary. -/
noncomputable def fcalc (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (g : ℂ → ℂ) :
    E →L[ℂ] E :=
  haveI := cayleyUnitary_isStarNormal hsa hcl
  cfc g (cayleyUnitary hsa hcl : E →L[ℂ] E)

/-- `cfc g U` commutes with `U`. -/
theorem fcalc_commute_cayley (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (g : ℂ → ℂ) :
    Commute (fcalc hsa hcl g) (cayleyUnitary hsa hcl : E →L[ℂ] E) := by
  haveI := cayleyUnitary_isStarNormal hsa hcl
  exact Commute.cfc (Commute.refl _)
    (cayleyUnitary_isStarNormal hsa hcl).star_comm_self g

/-- Pointwise form of that commutation. -/
theorem fcalc_cayley_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (g : ℂ → ℂ)
    (y : E) :
    fcalc hsa hcl g ((cayleyUnitary hsa hcl : E →L[ℂ] E) y)
      = (cayleyUnitary hsa hcl : E →L[ℂ] E) (fcalc hsa hcl g y) := by
  have h : (cayleyUnitary hsa hcl : E →L[ℂ] E) * (fcalc hsa hcl g)
      = (fcalc hsa hcl g) * (cayleyUnitary hsa hcl : E →L[ℂ] E) :=
    (fcalc_commute_cayley hsa hcl g).symm
  have hy := congrArg (fun S : E →L[ℂ] E => S y) h
  simpa using hy.symm

/-- `U` as a continuous linear map agrees with `cayley`. -/
@[simp] theorem cayleyUnitary_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (y : E) :
    (cayleyUnitary hsa hcl : E →L[ℂ] E) y = cayley hsa hcl y := by
  simp [cayleyUnitary, cayleyEquiv]
  rfl

/-- **The calculus preserves the domain.** -/
theorem fcalc_mem_domain (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (g : ℂ → ℂ)
    {v : E} (hv : v ∈ A.domain) : fcalc hsa hcl g v ∈ A.domain := by
  obtain ⟨y, hy⟩ := exists_sub_cayley_eq hsa hcl hv
  have hTv : fcalc hsa hcl g v
      = fcalc hsa hcl g y - cayley hsa hcl (fcalc hsa hcl g y) := by
    rw [← hy, map_sub]
    congr 1
    rw [← cayleyUnitary_apply hsa hcl, ← cayleyUnitary_apply hsa hcl]
    exact fcalc_cayley_apply hsa hcl g y
  rw [hTv]
  exact sub_cayley_mem_domain hsa hcl _

/-- **The calculus commutes with `A` on the domain.**

The operational content of the spectral theorem: for every `g`, `cfc g U` maps
`A.domain` into itself and `A ∘ cfc g U = cfc g U ∘ A` there. -/
theorem fcalc_commute_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed) (g : ℂ → ℂ)
    {v : E} (hv : v ∈ A.domain) :
    A ⟨fcalc hsa hcl g v, fcalc_mem_domain hsa hcl g hv⟩
      = fcalc hsa hcl g (A ⟨v, hv⟩) := by
  obtain ⟨y, hy⟩ := exists_sub_cayley_eq hsa hcl hv
  have hcomm : fcalc hsa hcl g (cayley hsa hcl y)
      = cayley hsa hcl (fcalc hsa hcl g y) := by
    rw [← cayleyUnitary_apply hsa hcl, ← cayleyUnitary_apply hsa hcl]
    exact fcalc_cayley_apply hsa hcl g y
  have hTv : fcalc hsa hcl g v
      = fcalc hsa hcl g y - cayley hsa hcl (fcalc hsa hcl g y) := by
    rw [← hy, map_sub, hcomm]
  have hleft : A ⟨fcalc hsa hcl g v, fcalc_mem_domain hsa hcl g hv⟩
      = Complex.I • (fcalc hsa hcl g y + cayley hsa hcl (fcalc hsa hcl g y)) := by
    have hsubst : (⟨fcalc hsa hcl g v, fcalc_mem_domain hsa hcl g hv⟩ : A.domain)
        = ⟨fcalc hsa hcl g y - cayley hsa hcl (fcalc hsa hcl g y),
            sub_cayley_mem_domain hsa hcl _⟩ := Subtype.ext hTv
    rw [hsubst]
    exact apply_sub_cayley hsa hcl _
  have hright : A ⟨v, hv⟩ = Complex.I • (y + cayley hsa hcl y) := by
    have hsubst : (⟨v, hv⟩ : A.domain)
        = ⟨y - cayley hsa hcl y, sub_cayley_mem_domain hsa hcl y⟩ :=
      Subtype.ext hy.symm
    rw [hsubst]
    exact apply_sub_cayley hsa hcl y
  rw [hleft, hright, map_smul, map_add, hcomm]

#print axioms fcalc_commute_cayley
#print axioms cayleyUnitary_apply
#print axioms fcalc_mem_domain
#print axioms fcalc_commute_apply

/-! ### The resolvent: what the calculus actually delivers

I claimed earlier that the pullback works for "continuous `f` with a limit at
infinity".  That is **wrong**, and the computation says why.  On the circle,
`z = e^{iθ}` gives

  `i(1+z)/(1-z) = -sin θ/(1 - cos θ) = -cot(θ/2)`

which is real — that is why `A` is self-adjoint — and runs to `-∞` as `θ → 0⁺`
but `+∞` as `θ → 0⁻`.  Approaching `z = 1` from the two sides of the circle
reaches the two *ends* of `ℝ`.  So `g = f ∘ (inverse Cayley)` is continuous at
`1` only if

  `lim_{x→+∞} f(x) = lim_{x→-∞} f(x)`

— the **same** limit, i.e. `f` extends to the *one-point* compactification.
Two different limits fails.

The consequence I should have drawn immediately: `e^{itx}` has **no** limit at
either end, so `e^{itA}` is **not** in the image of this pullback, and Stone's
theorem is *not* reachable from the continuous calculus.  The classical route
goes through a spectral *measure* and bounded *Borel* functions — so
projection-valued measures return, not as the foundation (which the Cayley
route genuinely avoided) but as the continuous-to-Borel extension.

What *is* reachable, and is what the spectrum condition is phrased in terms of,
is the **resolvent**: `(x - w)⁻¹ → 0` at both ends, so it extends by `0` at
`z = 1`.  `resolventSubZ` below is that operator, built directly from
`bijective_subZ` with no functional calculus at all — which is the honest way
to get it, since it needs no continuity argument. -/

/-- **The resolvent `(A - z)⁻¹` for non-real `z`**, as a linear equivalence.

Built from `bijective_subZ` directly.  No functional calculus and no
continuity side condition: `A - z` is bijective, so it simply inverts. -/
noncomputable def resolventEquiv (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) : A.domain ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (subZMap A z)
    (bijective_subZ (pmapSelfAdjointAt_of_isSelfAdjoint hsa)
      (pmapSymmetric_of_isSelfAdjoint hsa) hcl hz)

/-- `(A - z)⁻¹ : E → A.domain`. -/
noncomputable def resolvent (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) : E →ₗ[ℂ] A.domain :=
  (resolventEquiv hsa hcl hz).symm.toLinearMap

@[simp] theorem subZMap_resolvent (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (y : E) :
    subZMap A z (resolvent hsa hcl hz y) = y :=
  (resolventEquiv hsa hcl hz).apply_symm_apply y

@[simp] theorem resolvent_subZMap (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (x : A.domain) :
    resolvent hsa hcl hz (subZMap A z x) = x :=
  (resolventEquiv hsa hcl hz).symm_apply_apply x

/-- **The defining identity**: `(A - z)(A - z)⁻¹ y = y`. -/
theorem apply_resolvent (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (y : E) :
    A (resolvent hsa hcl hz y) - z • ((resolvent hsa hcl hz y : A.domain) : E) = y := by
  have h := subZMap_resolvent hsa hcl hz y
  rwa [subZMap_apply] at h

/-- **The resolvent is a contraction**, with the expected bound
`‖(A - z)⁻¹‖ ≤ 1/|Im z|`.

Immediate from `abs_im_mul_norm_le`, and it is the estimate the spectrum
condition is stated with. -/
theorem norm_resolvent_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (y : E) :
    |z.im| * ‖((resolvent hsa hcl hz y : A.domain) : E)‖ ≤ ‖y‖ := by
  have hb := abs_im_mul_norm_le (pmapSymmetric_toSymmetric
    (pmapSymmetric_of_isSelfAdjoint hsa)) z (resolvent hsa hcl hz y)
  rwa [apply_resolvent hsa hcl hz y] at hb

#print axioms subZMap_resolvent
#print axioms resolvent_subZMap
#print axioms apply_resolvent
#print axioms norm_resolvent_le

/-! ### Toward Stone: the resolvent as a bounded operator, and contractions

`cfc` cannot produce `e^{itA}` — the pullback of `e^{itx}` oscillates at
`z = 1`.  So Stone goes the other way, through

  `e^{itA} = lim_{n→∞} (I - i(t/n)A)^{-n}`

which uses **only the resolvent**.  Each factor is built here and shown to be a
contraction, which is what makes the limit converge.

The algebra: `I - isA = -is(A + i/s) = -is(A - z)` with `z = i·(-1/s)`, so

  `(I - isA)^{-1} = (i/s)(A - z)^{-1}`

and `|Im z| = 1/|s|`, so `norm_resolvent_le` gives `‖(A-z)^{-1}y‖ ≤ |s|‖y‖` and
the `1/|s|` prefactor cancels it exactly.  `‖(I - isA)^{-1}‖ ≤ 1`. -/

theorem im_I_mul_real (r : ℝ) : (Complex.I * (r : ℂ)).im = r := by simp

/-- **The resolvent as a bounded operator**, with `‖(A - z)^{-1}‖ ≤ 1/|Im z|`. -/
noncomputable def resolventCLM (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) : E →L[ℂ] E :=
  LinearMap.mkContinuous (A.domain.subtype.comp (resolvent hsa hcl hz)) |z.im|⁻¹
    (by
      intro y
      have h := norm_resolvent_le hsa hcl hz y
      have hpos : 0 < |z.im| := abs_pos.mpr hz
      have hgoal : ‖((resolvent hsa hcl hz y : A.domain) : E)‖ ≤ |z.im|⁻¹ * ‖y‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        linarith
      exact hgoal)

@[simp] theorem resolventCLM_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (y : E) :
    resolventCLM hsa hcl hz y = ((resolvent hsa hcl hz y : A.domain) : E) := rfl

theorem norm_resolventCLM_apply_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (y : E) :
    ‖resolventCLM hsa hcl hz y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
  rw [resolventCLM_apply]
  have h := norm_resolvent_le hsa hcl hz y
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- The point `z = i·(-1/s)`, whose resolvent builds `(I - isA)^{-1}`. -/
theorem yosidaPoint_im_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (Complex.I * ((-s⁻¹ : ℝ) : ℂ)).im ≠ 0 := by
  rw [im_I_mul_real]
  simpa using hs

/-- **`(I - isA)^{-1}`** for real `s ≠ 0`. -/
noncomputable def yosidaFactor (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) : E →L[ℂ] E :=
  (Complex.I / (s : ℂ)) • resolventCLM hsa hcl (yosidaPoint_im_ne_zero hs)

/-- **It is a contraction.**

The `1/|s|` from the scalar cancels the `|s|` from the resolvent bound exactly,
so the norm is at most `1` — uniformly in `s`.  That uniformity is what makes
`(I - i(t/n)A)^{-n}` stay bounded as `n → ∞`. -/
theorem norm_yosidaFactor_apply_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (y : E) :
    ‖yosidaFactor hsa hcl hs y‖ ≤ ‖y‖ := by
  have hres := norm_resolventCLM_apply_le hsa hcl (yosidaPoint_im_ne_zero hs) y
  rw [im_I_mul_real] at hres
  have hsabs : |(-s⁻¹ : ℝ)| = |s|⁻¹ := by
    rw [abs_neg, abs_inv]
  rw [hsabs, inv_inv] at hres
  have hscal : ‖(Complex.I / (s : ℂ))‖ = |s|⁻¹ := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, one_div, Real.norm_eq_abs]
  calc ‖yosidaFactor hsa hcl hs y‖
      = ‖(Complex.I / (s : ℂ))‖ * ‖resolventCLM hsa hcl (yosidaPoint_im_ne_zero hs) y‖ := by
        rw [yosidaFactor, smul_apply, norm_smul]
    _ ≤ |s|⁻¹ * (|s| * ‖y‖) := by
        rw [hscal]
        exact mul_le_mul_of_nonneg_left hres (by positivity)
    _ = ‖y‖ := by
        have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
        field_simp

/-- **`(I - isA)` inverts it**: applied to `yosidaFactor y`, we recover `y`. -/
theorem yosidaFactor_inverts (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (y : E) :
    ((Complex.I / (s : ℂ)) • (A (resolvent hsa hcl (yosidaPoint_im_ne_zero hs) y)
        - (Complex.I * ((-s⁻¹ : ℝ) : ℂ))
          • ((resolvent hsa hcl (yosidaPoint_im_ne_zero hs) y : A.domain) : E))) =
      (Complex.I / (s : ℂ)) • y := by
  rw [apply_resolvent hsa hcl (yosidaPoint_im_ne_zero hs) y]

#print axioms im_I_mul_real
#print axioms resolventCLM_apply
#print axioms norm_resolventCLM_apply_le
#print axioms yosidaPoint_im_ne_zero
#print axioms norm_yosidaFactor_apply_le
#print axioms yosidaFactor_inverts

/-! ### Stone, step 2 and 3: the powers, and convergence on the domain

Step 2 is immediate from step 1: the `n`-th power of a contraction is a
contraction, by induction.  That is what keeps `(I - i(t/n)A)^{-n}` bounded as
`n → ∞`.

Step 3 is the estimate that makes the limit *exist*, and it is the piece I
flagged as the genuinely hard one.  It turns out to be short, for a reason
worth stating: on the domain,

  `R_s y - y = R_s((I - isA)y - y + isA y) = is·R_s(A y)`

so `‖R_s y - y‖ ≤ |s|·‖A y‖` — the contraction bound does all the work and the
convergence rate is linear in `s`.  Off the domain it extends by density, which
is the standard three-epsilon argument and the remaining step. -/

/-- `(I - isA)^{-n}`. -/
noncomputable def yosidaPow (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (n : ℕ) : E →L[ℂ] E :=
  (yosidaFactor hsa hcl hs) ^ n

/-- **Step 2: the powers are contractions, uniformly in `n` and `s`.** -/
theorem norm_yosidaPow_apply_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (n : ℕ) (y : E) :
    ‖yosidaPow hsa hcl hs n y‖ ≤ ‖y‖ := by
  induction n generalizing y with
  | zero => simp [yosidaPow]
  | succ n ih =>
      have hstep : yosidaPow hsa hcl hs (n + 1) y
          = yosidaPow hsa hcl hs n (yosidaFactor hsa hcl hs y) := by
        simp [yosidaPow, pow_succ]
      rw [hstep]
      exact le_trans (ih _) (norm_yosidaFactor_apply_le hsa hcl hs y)

omit [CompleteSpace E] in
/-- `(I - isA)x` rewritten through the resolvent's own shift. -/
theorem sub_smul_apply_eq {s : ℝ} (hs : s ≠ 0) (x : A.domain) :
    (x : E) - (Complex.I * (s : ℂ)) • A x
      = (-(Complex.I * (s : ℂ))) • subZMap A (Complex.I * ((-s⁻¹ : ℝ) : ℂ)) x := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hcast : ((-s⁻¹ : ℝ) : ℂ) = -(s : ℂ)⁻¹ := by push_cast; ring
  have hss : (-(Complex.I * (s : ℂ))) * (Complex.I * ((-s⁻¹ : ℝ) : ℂ)) = -1 := by
    rw [hcast]
    have hexp : (-(Complex.I * (s : ℂ))) * (Complex.I * -(s : ℂ)⁻¹)
        = (Complex.I * Complex.I) * ((s : ℂ) * (s : ℂ)⁻¹) := by ring
    rw [hexp, Complex.I_mul_I, mul_inv_cancel₀ hs', mul_one]
  rw [subZMap_apply, smul_sub, smul_smul, hss, neg_one_smul, sub_neg_eq_add,
    neg_smul]
  abel

/-- **`(I - isA)^{-1}` inverts `(I - isA)` on the domain.** -/
theorem yosidaFactor_apply_of_mem (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (x : A.domain) :
    yosidaFactor hsa hcl hs ((x : E) - (Complex.I * (s : ℂ)) • A x) = (x : E) := by
  rw [sub_smul_apply_eq hs x, yosidaFactor, smul_apply, map_smul,
    resolventCLM_apply, resolvent_subZMap]
  rw [smul_smul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have : (Complex.I / (s : ℂ)) * (-(Complex.I * (s : ℂ))) = 1 := by
    field_simp
    simp [Complex.I_sq]
  rw [this, one_smul]

/-- **Step 3: linear convergence on the domain.**

`‖(I - isA)^{-1} y - y‖ ≤ |s|·‖A y‖`.  So `R_s → I` strongly on `A.domain`,
with rate `|s|`, and density extends it to all of `E`. -/
theorem norm_yosidaFactor_sub_self_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (x : A.domain) :
    ‖yosidaFactor hsa hcl hs (x : E) - (x : E)‖ ≤ |s| * ‖A x‖ := by
  have hinv := yosidaFactor_apply_of_mem hsa hcl hs x
  have hdiff : yosidaFactor hsa hcl hs ((Complex.I * (s : ℂ)) • A x)
      = yosidaFactor hsa hcl hs (x : E) - (x : E) := by
    have harg : (Complex.I * (s : ℂ)) • A x
        = (x : E) - ((x : E) - (Complex.I * (s : ℂ)) • A x) := by abel
    rw [harg, map_sub, hinv]
  rw [← hdiff]
  refine le_trans (norm_yosidaFactor_apply_le hsa hcl hs _) ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- The domain is dense, so step 3 extends to all of `E` — the one remaining
ingredient for strong convergence. -/
theorem domain_dense (hsa : IsSelfAdjoint A) : Dense (A.domain : Set E) :=
  hsa.dense_domain

#print axioms norm_yosidaPow_apply_le
#print axioms sub_smul_apply_eq
#print axioms yosidaFactor_apply_of_mem
#print axioms norm_yosidaFactor_sub_self_le
#print axioms domain_dense

/-! ### Stone, step 4: convergence off the domain, by density

Step 3 gave `‖R_s y - y‖ ≤ |s|·‖A y‖` for `y` in the domain.  Density extends
it to all of `E` by the usual three-epsilon split: approximate `y` by `v` in the
domain, use the **contraction bound** on `R_s(y - v)` — which is where step 1
earns its keep off the domain — and step 3 on `v`.

Stated in ε–δ form rather than as a `Tendsto`, because the `s ≠ 0` side
condition makes the filter formulation awkward and buys nothing here. -/

/-- **Step 4: `R_s → I` strongly on all of `E`.**

For every `y` and every `ε`, there is a `δ` such that `|s| < δ` forces
`‖R_s y - y‖ < ε`.  No assumption that `y` is in the domain. -/
theorem exists_delta_norm_yosidaFactor_sub_self_lt (hsa : IsSelfAdjoint A)
    (hcl : A.IsClosed) (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s : ℝ} (hs : s ≠ 0), |s| < δ →
      ‖yosidaFactor hsa hcl hs y - y‖ < ε := by
  obtain ⟨v, hvmem, hvdist⟩ :=
    Metric.mem_closure_iff.mp (hsa.dense_domain y) (ε / 3) (by positivity)
  set x : A.domain := ⟨v, hvmem⟩ with hxdef
  refine ⟨ε / (3 * (‖A x‖ + 1)), by positivity, ?_⟩
  intro s hs hsδ
  have hvy : ‖y - v‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hmid : |s| * ‖A x‖ < ε / 3 := by
    have hpos : 0 < ‖A x‖ + 1 := by positivity
    have hle : |s| * ‖A x‖ ≤ |s| * (‖A x‖ + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    have hc : (0:ℝ) < ‖A x‖ + 1 := by positivity
    have hlt : |s| * (‖A x‖ + 1) < ε / 3 := by
      calc |s| * (‖A x‖ + 1)
          < ε / (3 * (‖A x‖ + 1)) * (‖A x‖ + 1) := mul_lt_mul_of_pos_right hsδ hc
        _ = ε / 3 := by field_simp
    linarith
  have hcontr : ‖yosidaFactor hsa hcl hs y - yosidaFactor hsa hcl hs v‖ ≤ ‖y - v‖ := by
    rw [← map_sub]
    exact norm_yosidaFactor_apply_le hsa hcl hs _
  have hstep3 : ‖yosidaFactor hsa hcl hs v - v‖ ≤ |s| * ‖A x‖ :=
    norm_yosidaFactor_sub_self_le hsa hcl hs x
  have hsplit : ‖yosidaFactor hsa hcl hs y - y‖
      ≤ ‖yosidaFactor hsa hcl hs y - yosidaFactor hsa hcl hs v‖
        + ‖yosidaFactor hsa hcl hs v - v‖ + ‖v - y‖ := by
    have h1 : yosidaFactor hsa hcl hs y - y
        = (yosidaFactor hsa hcl hs y - yosidaFactor hsa hcl hs v)
          + (yosidaFactor hsa hcl hs v - v) + (v - y) := by abel
    rw [h1]
    exact le_trans (norm_add_le _ _) (by
      gcongr
      exact norm_add_le _ _)
  have hvy' : ‖v - y‖ < ε / 3 := by
    rw [← neg_sub, norm_neg]; exact hvy
  linarith

#print axioms exists_delta_norm_yosidaFactor_sub_self_lt

/-! ### Stone, step 5a: telescoping for commuting contractions

The engine of step 5.  For commuting contractions `S`, `T`,

  `‖Sⁿy - Tⁿy‖ ≤ n·‖(S - T)y‖`

which is the estimate that turns "`R_s → I` as `s → 0`" into "`R_{t/n}ⁿ` is
Cauchy in `n`".  The proof is induction, and the only two facts it uses are the
contraction bounds and that `S - T` can be pushed through `Tⁿ` — which is
commutativity.

Stated for arbitrary continuous linear maps on a normed space, not for the
resolvent, because nothing here is about the resolvent. -/

section Telescope

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For continuous linear maps the monoid product *is* composition, so this is
definitional. -/
theorem mul_apply_eq (S T : F →L[ℂ] F) (y : F) : (S * T) y = S (T y) := rfl

/-- Powers of a contraction are contractions. -/
theorem norm_pow_apply_le {S : F →L[ℂ] F} (hS : ∀ y, ‖S y‖ ≤ ‖y‖) :
    ∀ (m : ℕ) (z : F), ‖(S ^ m) z‖ ≤ ‖z‖ := by
  intro m
  induction m with
  | zero => intro z; simp
  | succ k ih =>
      intro z
      have hsp : (S ^ (k + 1)) z = S ((S ^ k) z) := by rw [pow_succ']; rfl
      rw [hsp]
      exact le_trans (hS _) (ih z)

/-- **Telescoping estimate.**  For commuting contractions, the `n`-th powers
differ by at most `n` times the difference. -/
theorem norm_pow_apply_sub_pow_apply_le {S T : F →L[ℂ] F} (hST : Commute S T)
    (hS : ∀ y, ‖S y‖ ≤ ‖y‖) (hT : ∀ y, ‖T y‖ ≤ ‖y‖) (n : ℕ) (y : F) :
    ‖(S ^ n) y - (T ^ n) y‖ ≤ n * ‖S y - T y‖ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
      have hcomm : S ((T ^ n) y) = (T ^ n) (S y) :=
        congrArg (fun M : F →L[ℂ] F => M y) (hST.pow_right n)
      have hTT : T ((T ^ n) y) = (T ^ n) (T y) :=
        congrArg (fun M : F →L[ℂ] F => M y) ((Commute.refl T).pow_right n)
      have hsS : (S ^ (n + 1)) y = S ((S ^ n) y) := by rw [pow_succ']; rfl
      have hsT : (T ^ (n + 1)) y = T ((T ^ n) y) := by rw [pow_succ']; rfl
      rw [hsS, hsT]
      have hchain : S ((S ^ n) y) - T ((T ^ n) y)
          = S ((S ^ n) y - (T ^ n) y) + (T ^ n) (S y - T y) := by
        rw [map_sub, map_sub, ← hcomm, ← hTT]
        abel
      rw [hchain]
      refine le_trans (norm_add_le _ _) ?_
      have hb1 : ‖S ((S ^ n) y - (T ^ n) y)‖ ≤ (n : ℝ) * ‖S y - T y‖ :=
        le_trans (hS _) (ih y)
      have hb2 : ‖(T ^ n) (S y - T y)‖ ≤ ‖S y - T y‖ := norm_pow_apply_le hT n _
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

end Telescope

#print axioms mul_apply_eq
#print axioms norm_pow_apply_le
#print axioms norm_pow_apply_sub_pow_apply_le

/-! ### Stone, step 5b: the first resolvent identity, and commutativity

`R(z) - R(w) = (z - w)·R(z)R(w)`.

The proof is injectivity of `A - z`: apply it to both sides and they agree, the
left side because `A R(w)y = y + w·R(w)y` turns `(A - z)R(w)y` into
`y + (w - z)R(w)y`.  No analysis — `bijective_subZ` does the work.

Commutativity follows by adding the identity to its `z ↔ w` swap: the two
prefactors cancel and leave `R(z)R(w) = R(w)R(z)`, which is step 5a's
`Commute` hypothesis. -/

/-- **The first resolvent identity.** -/
theorem resolvent_sub_resolvent (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (y : E) :
    resolvent hsa hcl hz y - resolvent hsa hcl hw y
      = (z - w) • resolvent hsa hcl hz
          ((resolvent hsa hcl hw y : A.domain) : E) := by
  have hinj := (bijective_subZ (pmapSelfAdjointAt_of_isSelfAdjoint hsa)
    (pmapSymmetric_of_isSelfAdjoint hsa) hcl hz).1
  refine hinj ?_
  have hAw : A (resolvent hsa hcl hw y)
      = y + w • ((resolvent hsa hcl hw y : A.domain) : E) :=
    sub_eq_iff_eq_add.mp (apply_resolvent hsa hcl hw y)
  have hleft : subZMap A z (resolvent hsa hcl hz y - resolvent hsa hcl hw y)
      = (z - w) • ((resolvent hsa hcl hw y : A.domain) : E) := by
    rw [map_sub, subZMap_resolvent, subZMap_apply, hAw, sub_smul]
    abel
  have hright : subZMap A z ((z - w) • resolvent hsa hcl hz
      ((resolvent hsa hcl hw y : A.domain) : E))
      = (z - w) • ((resolvent hsa hcl hw y : A.domain) : E) := by
    rw [map_smul, subZMap_resolvent]
  rw [hleft, hright]

/-- Pointwise, in `E`. -/
theorem resolventCLM_sub_resolventCLM (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (y : E) :
    resolventCLM hsa hcl hz y - resolventCLM hsa hcl hw y
      = (z - w) • resolventCLM hsa hcl hz (resolventCLM hsa hcl hw y) := by
  have h := resolvent_sub_resolvent hsa hcl hz hw y
  have hc := congrArg (fun x : A.domain => (x : E)) h
  simpa using hc

/-- **The resolvents commute.** -/
theorem resolventCLM_commute (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Commute (resolventCLM hsa hcl hz) (resolventCLM hsa hcl hw) := by
  rcases eq_or_ne z w with rfl | hne
  · exact Commute.refl _
  · refine ContinuousLinearMap.ext fun y => ?_
    have h1 := resolventCLM_sub_resolventCLM hsa hcl hz hw y
    have h2 := resolventCLM_sub_resolventCLM hsa hcl hw hz y
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr hne
    have h2' : (z - w) • resolventCLM hsa hcl hw (resolventCLM hsa hcl hz y)
        = resolventCLM hsa hcl hz y - resolventCLM hsa hcl hw y := by
      have hflip : (z - w) = -(w - z) := by ring
      rw [hflip, neg_smul, ← h2]
      abel
    have key : (z - w) • (resolventCLM hsa hcl hz (resolventCLM hsa hcl hw y)
        - resolventCLM hsa hcl hw (resolventCLM hsa hcl hz y)) = 0 := by
      rw [smul_sub, ← h1, h2', sub_self]
    rcases smul_eq_zero.mp key with h | h
    · exact absurd h hzw
    · show resolventCLM hsa hcl hz (resolventCLM hsa hcl hw y)
          = resolventCLM hsa hcl hw (resolventCLM hsa hcl hz y)
      rwa [sub_eq_zero] at h

#print axioms resolvent_sub_resolvent
#print axioms resolventCLM_sub_resolventCLM
#print axioms resolventCLM_commute

/-! ### Stone, step 5c: the Yosida approximation

Comparing `(I - i(t/n)A)^{-n}` across different `n` directly is awkward — the
exponents differ, so the telescoping estimate does not apply as it stands.  The
classical fix is to replace `A` by a **bounded** approximation and exponentiate
*that*, where the exponential is a power series.

Rearranging `(I - isA)R_s = I` gives `isA R_s = R_s - I`, hence

  `A_s := A R_s = (R_s - I)/(is)`

which is manifestly bounded: a difference of contractions over `is`.  So
`‖A_s‖ ≤ 2/|s|` with **no domain condition** — `A_s` is defined on all of `E`
even though `A` is not.

And on the domain `A_s y = R_s(A y)`, so step 4 gives `A_s y → A y` for free:
the approximation converges because the resolvent does, read at `A y`. -/

/-- **The Yosida approximation** `A_s = A(I - isA)^{-1} = (R_s - I)/(is)`,
a bounded operator on all of `E`. -/
noncomputable def yosidaApprox (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) : E →L[ℂ] E :=
  ((Complex.I * (s : ℂ))⁻¹) • (yosidaFactor hsa hcl hs - 1)

theorem yosidaApprox_apply (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (y : E) :
    yosidaApprox hsa hcl hs y
      = ((Complex.I * (s : ℂ))⁻¹) • (yosidaFactor hsa hcl hs y - y) := by
  simp [yosidaApprox]

/-- **It is bounded**, by `2/|s|`, with no domain condition. -/
theorem norm_yosidaApprox_apply_le (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (y : E) :
    ‖yosidaApprox hsa hcl hs y‖ ≤ (2 / |s|) * ‖y‖ := by
  have hsabs : (0:ℝ) < |s| := abs_pos.mpr hs
  have hscal : ‖((Complex.I * (s : ℂ))⁻¹)‖ = |s|⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hdiff : ‖yosidaFactor hsa hcl hs y - y‖ ≤ 2 * ‖y‖ := by
    refine le_trans (norm_sub_le _ _) ?_
    have := norm_yosidaFactor_apply_le hsa hcl hs y
    linarith
  rw [yosidaApprox_apply, norm_smul, hscal]
  calc |s|⁻¹ * ‖yosidaFactor hsa hcl hs y - y‖
      ≤ |s|⁻¹ * (2 * ‖y‖) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 / |s| * ‖y‖ := by field_simp

/-- **On the domain it is `R_s ∘ A`.** -/
theorem yosidaApprox_eq_of_mem (hsa : IsSelfAdjoint A) (hcl : A.IsClosed)
    {s : ℝ} (hs : s ≠ 0) (x : A.domain) :
    yosidaApprox hsa hcl hs (x : E) = yosidaFactor hsa hcl hs (A x) := by
  have hne : (Complex.I * (s : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or]
    exact_mod_cast hs
  have hinv := yosidaFactor_apply_of_mem hsa hcl hs x
  have hlin : yosidaFactor hsa hcl hs (x : E)
      - (Complex.I * (s : ℂ)) • yosidaFactor hsa hcl hs (A x) = (x : E) := by
    rw [← map_smul, ← map_sub]
    exact hinv
  have hexp : yosidaFactor hsa hcl hs (x : E)
      = (x : E) + (Complex.I * (s : ℂ)) • yosidaFactor hsa hcl hs (A x) :=
    sub_eq_iff_eq_add.mp hlin
  have hkey : yosidaFactor hsa hcl hs (x : E) - (x : E)
      = (Complex.I * (s : ℂ)) • yosidaFactor hsa hcl hs (A x) := by
    rw [hexp]; abel
  rw [yosidaApprox_apply, hkey, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Step 5c: `A_s → A` on the domain**, with the rate inherited from step 4.

A corollary, not a new argument. -/
theorem exists_delta_norm_yosidaApprox_sub_le (hsa : IsSelfAdjoint A)
    (hcl : A.IsClosed) (x : A.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s : ℝ} (hs : s ≠ 0), |s| < δ →
      ‖yosidaApprox hsa hcl hs (x : E) - A x‖ < ε := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_delta_norm_yosidaFactor_sub_self_lt hsa hcl (A x) hε
  refine ⟨δ, hδpos, ?_⟩
  intro s hs hsδ
  rw [yosidaApprox_eq_of_mem hsa hcl hs x]
  exact hδ hs hsδ

#print axioms yosidaApprox_apply
#print axioms norm_yosidaApprox_apply_le
#print axioms yosidaApprox_eq_of_mem
#print axioms exists_delta_norm_yosidaApprox_sub_le

end Closed

#print axioms pmapSymmetric_toSymmetric
#print axioms pmap_norm_add_I_sq
#print axioms add_I_injective
#print axioms sub_I_injective
#print axioms cayley_isometric

end PMap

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
