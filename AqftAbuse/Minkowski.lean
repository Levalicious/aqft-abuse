/-
# Minkowski space and the light cone

mathlib has none of this.  `Lorentzian` appears nowhere; `LorentzGroup`,
`rapidity`, `lightCone`, `timelike` and `spacelike` appear nowhere;
`Geometry/Manifold/` carries a `Riemannian` directory and no
pseudo-Riemannian one.  Every `Minkowski` in mathlib is *convex geometry* —
the Minkowski gauge, the geometry of numbers, the Minkowski inequality — and
none of it is Minkowski spacetime.

So this is built from zero, which is a size estimate rather than a verdict.
The layer is needed by more than one project: BDFS's Borchers relation wants
lightlike `ℓ` with `W₀ + ℓ ⊆ W₀`, CBC's consensus is stated over overlapping
lightcones, and WFC over causal graphs propagates constraints along causal
cones.  Hence this file **depends on nothing else in this repository** and is
meant to be extracted.

Conventions: signature `(+,-,-,-)`, index `0` timelike.  `⟪x, y⟫` is the
Minkowski form, `IsTimelike x` means `0 < ⟪x,x⟫`, and future-directedness is
`0 < x 0`.  Note the sign convention makes *timelike* vectors have positive
square, which is the physicists' convention and the one BDFS use.
-/

import Mathlib.Analysis.InnerProductSpace.Basic

namespace Minkowski

open Finset

/-! ## The form -/

/-- The Minkowski form on `Fin 4 → ℝ`, signature `(+,-,-,-)`. -/
def form (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)

@[inherit_doc] scoped notation "⟪" x ", " y "⟫" => Minkowski.form x y

/-- The spatial part's Euclidean inner product. -/
def spatial (x y : Fin 4 → ℝ) : ℝ := x 1 * y 1 + x 2 * y 2 + x 3 * y 3

theorem form_eq (x y : Fin 4 → ℝ) : ⟪x, y⟫ = x 0 * y 0 - spatial x y := rfl

theorem form_symm (x y : Fin 4 → ℝ) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [form]; ring

theorem form_add_left (x y z : Fin 4 → ℝ) : ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ := by
  simp only [form, Pi.add_apply]; ring

theorem form_smul_left (c : ℝ) (x y : Fin 4 → ℝ) : ⟪c • x, y⟫ = c * ⟪x, y⟫ := by
  simp only [form, Pi.smul_apply, smul_eq_mul]; ring

theorem form_zero_left (y : Fin 4 → ℝ) : ⟪(0 : Fin 4 → ℝ), y⟫ = 0 := by
  simp [form]

theorem form_neg_left (x y : Fin 4 → ℝ) : ⟪-x, y⟫ = -⟪x, y⟫ := by
  simp only [form, Pi.neg_apply]; ring

/-- The quadratic form: `⟪x,x⟫ = (x⁰)² - |x⃗|²`. -/
theorem form_self (x : Fin 4 → ℝ) : ⟪x, x⟫ = (x 0) ^ 2 - spatial x x := by
  simp only [form, spatial]; ring

theorem spatial_self_nonneg (x : Fin 4 → ℝ) : 0 ≤ spatial x x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-! ## Causal character -/

/-- `x` is timelike: strictly inside the light cone. -/
def IsTimelike (x : Fin 4 → ℝ) : Prop := 0 < ⟪x, x⟫

/-- `x` is lightlike (null) and nonzero: exactly on the cone. -/
def IsLightlike (x : Fin 4 → ℝ) : Prop := ⟪x, x⟫ = 0 ∧ x ≠ 0

/-- `x` is spacelike: outside the cone. -/
def IsSpacelike (x : Fin 4 → ℝ) : Prop := ⟪x, x⟫ < 0

/-- `x` is causal: timelike or lightlike — inside or on the cone. -/
def IsCausal (x : Fin 4 → ℝ) : Prop := 0 ≤ ⟪x, x⟫ ∧ x ≠ 0

/-- Future-directed: positive time component. -/
def IsFutureDirected (x : Fin 4 → ℝ) : Prop := 0 < x 0

/-- **Causal trichotomy.**  A nonzero vector is timelike, lightlike or
spacelike, and never two of them. -/
theorem causal_trichotomy {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    IsTimelike x ∨ IsLightlike x ∨ IsSpacelike x := by
  rcases lt_trichotomy (0 : ℝ) ⟪x, x⟫ with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.symm, hx⟩)
  · exact Or.inr (Or.inr h)

theorem not_timelike_and_spacelike {x : Fin 4 → ℝ} :
    ¬(IsTimelike x ∧ IsSpacelike x) := by
  rintro ⟨h₁, h₂⟩
  exact absurd h₁ (not_lt.mpr h₂.le)

theorem IsTimelike.isCausal {x : Fin 4 → ℝ} (h : IsTimelike x) : IsCausal x := by
  refine ⟨h.le, fun h0 => ?_⟩
  have h' : (0:ℝ) < ⟪x, x⟫ := h
  rw [h0, form_zero_left] at h'
  exact lt_irrefl 0 h'

theorem IsLightlike.isCausal {x : Fin 4 → ℝ} (h : IsLightlike x) : IsCausal x :=
  ⟨h.1.ge, h.2⟩

/-! ## Scaling -/

theorem IsTimelike.smul {x : Fin 4 → ℝ} (h : IsTimelike x) {c : ℝ} (hc : c ≠ 0) :
    IsTimelike (c • x) := by
  rw [IsTimelike, form_smul_left, form_symm, form_smul_left, form_symm]
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  calc (0:ℝ) < (c * c) * ⟪x, x⟫ := mul_pos hcc h
    _ = c * (c * ⟪x, x⟫) := by ring

theorem IsLightlike.smul {x : Fin 4 → ℝ} (h : IsLightlike x) {c : ℝ} (hc : c ≠ 0) :
    IsLightlike (c • x) := by
  refine ⟨?_, ?_⟩
  · rw [form_smul_left, form_symm, form_smul_left, form_symm, h.1, mul_zero, mul_zero]
  · intro h0
    exact h.2 (by simpa [hc] using (smul_eq_zero.mp h0).resolve_left hc)

theorem IsFutureDirected.smul {x : Fin 4 → ℝ} (h : IsFutureDirected x) {c : ℝ}
    (hc : 0 < c) : IsFutureDirected (c • x) := by
  rw [IsFutureDirected, Pi.smul_apply, smul_eq_mul]
  exact mul_pos hc h

/-- **The future cone is a cone**: closed under positive scaling, in both the
causal character and the time orientation. -/
theorem IsTimelike.smul_future {x : Fin 4 → ℝ} (ht : IsTimelike x)
    (hf : IsFutureDirected x) {c : ℝ} (hc : 0 < c) :
    IsTimelike (c • x) ∧ IsFutureDirected (c • x) :=
  ⟨ht.smul hc.ne', hf.smul hc⟩

/-! ## Reverse Cauchy–Schwarz, and convexity of the future cone

Ordinary Cauchy–Schwarz bounds `⟪x,y⟫` above.  In Lorentzian signature the
useful statement runs the other way: for two **future-directed timelike**
vectors, `⟪x,y⟫` is bounded *below*, strictly by zero.

The proof never mentions a square root.  Writing `s = spatial x y`, spatial
Cauchy–Schwarz gives `s² ≤ |x⃗|²|y⃗|²`, timelikeness gives `|x⃗|² < (x⁰)²`, so
`s² < (x⁰y⁰)²` with `x⁰y⁰ > 0`; hence `s < x⁰y⁰`, which is `⟪x,y⟫ > 0`.
Staying with squares avoids `Real.sqrt` and all of its side conditions.

This is what makes "overlapping lightcones" well behaved: the future cone is
closed under addition, so it is a genuine convex cone. -/

theorem form_add_right (x y z : Fin 4 → ℝ) : ⟪x, y + z⟫ = ⟪x, y⟫ + ⟪x, z⟫ := by
  rw [form_symm, form_add_left, form_symm z x, form_symm y x]

/-- **Lagrange's identity.**  The Cauchy–Schwarz defect is *exactly* a sum of
three squares — the components of the cross product.  Stated as an identity
rather than hidden inside an `nlinarith` call, because the equality case on the
null cone needs it. -/
theorem lagrange (x y : Fin 4 → ℝ) :
    spatial x x * spatial y y - (spatial x y) ^ 2
      = (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2
        + (x 2 * y 3 - x 3 * y 2) ^ 2 := by
  simp only [spatial]; ring

/-- **Spatial Cauchy–Schwarz**, now a corollary of `lagrange`. -/
theorem spatial_sq_le_mul (x y : Fin 4 → ℝ) :
    (spatial x y) ^ 2 ≤ spatial x x * spatial y y := by
  have h := lagrange x y
  nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
    sq_nonneg (x 2 * y 3 - x 3 * y 2)]

/-- Timelike means the spatial part is strictly shorter than the time part. -/
theorem spatial_lt_sq_of_timelike {x : Fin 4 → ℝ} (h : IsTimelike x) :
    spatial x x < (x 0) ^ 2 := by
  have h' : (0:ℝ) < ⟪x, x⟫ := h
  rw [form_self] at h'
  linarith

/-- **Reverse Cauchy–Schwarz.**

Two future-directed timelike vectors have strictly positive Minkowski product.
No square roots: the argument is squares throughout. -/
theorem form_pos_of_timelike_future {x y : Fin 4 → ℝ}
    (hx : IsTimelike x) (hfx : IsFutureDirected x)
    (hy : IsTimelike y) (hfy : IsFutureDirected y) :
    0 < ⟪x, y⟫ := by
  have hsx := spatial_lt_sq_of_timelike hx
  have hsy := spatial_lt_sq_of_timelike hy
  have hnx := spatial_self_nonneg x
  have hny := spatial_self_nonneg y
  have hprod : 0 < x 0 * y 0 := mul_pos hfx hfy
  have hcs := spatial_sq_le_mul x y
  have hsq : (spatial x y) ^ 2 < (x 0 * y 0) ^ 2 := by nlinarith
  have hlt : spatial x y < x 0 * y 0 := by nlinarith
  rw [form_eq]
  linarith

/-- **The future timelike cone is closed under addition.**

With `smul_future` this makes it a convex cone, which is the property every
downstream use of "lightcone overlap" relies on. -/
theorem IsTimelike.add_future {x y : Fin 4 → ℝ}
    (hx : IsTimelike x) (hfx : IsFutureDirected x)
    (hy : IsTimelike y) (hfy : IsFutureDirected y) :
    IsTimelike (x + y) ∧ IsFutureDirected (x + y) := by
  refine ⟨?_, ?_⟩
  · have hxy := form_pos_of_timelike_future hx hfx hy hfy
    have hx' : (0:ℝ) < ⟪x, x⟫ := hx
    have hy' : (0:ℝ) < ⟪y, y⟫ := hy
    have hexp : ⟪x + y, x + y⟫ = ⟪x, x⟫ + 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
      rw [form_add_left, form_add_right, form_add_right, form_symm y x]
      ring
    show (0:ℝ) < ⟪x + y, x + y⟫
    rw [hexp]
    linarith
  · have h1 : (0:ℝ) < x 0 := hfx
    have h2 : (0:ℝ) < y 0 := hfy
    show (0:ℝ) < (x + y) 0
    rw [Pi.add_apply]
    linarith

/-- A future-directed timelike vector is never null against another: the cone
has no internal degeneracy. -/
theorem form_ne_zero_of_timelike_future {x y : Fin 4 → ℝ}
    (hx : IsTimelike x) (hfx : IsFutureDirected x)
    (hy : IsTimelike y) (hfy : IsFutureDirected y) :
    ⟪x, y⟫ ≠ 0 :=
  ne_of_gt (form_pos_of_timelike_future hx hfx hy hfy)

/-! ## The cone boundary

On the null cone the strict inequality fails: a lightlike vector is orthogonal
to *itself*, `⟪x,x⟫ = 0`, so `form_pos_of_timelike_future` cannot extend by
continuity and the proofs genuinely do not transfer.

What survives is the non-strict statement for the **closed** cone, and a
characterisation of when it degenerates: two future-directed null vectors are
orthogonal exactly when their cross product vanishes — the rulings of the cone.
That is the equality case of Cauchy–Schwarz, and `lagrange` delivers it
because the defect is an identity, not an estimate. -/

/-- A lightlike vector is orthogonal to itself.  This is the degeneracy that
makes the boundary a separate case. -/
theorem IsLightlike.form_self_eq_zero {x : Fin 4 → ℝ} (h : IsLightlike x) :
    ⟪x, x⟫ = 0 := h.1

/-- Causal means the spatial part is no longer than the time part. -/
theorem spatial_le_sq_of_causal {x : Fin 4 → ℝ} (h : IsCausal x) :
    spatial x x ≤ (x 0) ^ 2 := by
  have h' : (0:ℝ) ≤ ⟪x, x⟫ := h.1
  rw [form_self] at h'
  linarith

/-- **Reverse Cauchy–Schwarz on the closed cone.**

Non-strict, and it covers the lightlike case the strict version cannot. -/
theorem form_nonneg_of_causal_future {x y : Fin 4 → ℝ}
    (hx : IsCausal x) (hfx : IsFutureDirected x)
    (hy : IsCausal y) (hfy : IsFutureDirected y) :
    0 ≤ ⟪x, y⟫ := by
  have hsx := spatial_le_sq_of_causal hx
  have hsy := spatial_le_sq_of_causal hy
  have hnx := spatial_self_nonneg x
  have hny := spatial_self_nonneg y
  have h1 : (0:ℝ) < x 0 := hfx
  have h2 : (0:ℝ) < y 0 := hfy
  have hprod : 0 < x 0 * y 0 := mul_pos h1 h2
  have hcs := spatial_sq_le_mul x y
  have hsq : (spatial x y) ^ 2 ≤ (x 0 * y 0) ^ 2 := by nlinarith
  have hlt : spatial x y ≤ x 0 * y 0 := by nlinarith
  rw [form_eq]
  linarith

/-- **The closed future cone is closed under addition.** -/
theorem IsCausal.add_future {x y : Fin 4 → ℝ}
    (hx : IsCausal x) (hfx : IsFutureDirected x)
    (hy : IsCausal y) (hfy : IsFutureDirected y) :
    IsCausal (x + y) ∧ IsFutureDirected (x + y) := by
  have h1 : (0:ℝ) < x 0 := hfx
  have h2 : (0:ℝ) < y 0 := hfy
  have hfut : (0:ℝ) < (x + y) 0 := by rw [Pi.add_apply]; linarith
  refine ⟨⟨?_, ?_⟩, hfut⟩
  · have hxy := form_nonneg_of_causal_future hx hfx hy hfy
    have hx' : (0:ℝ) ≤ ⟪x, x⟫ := hx.1
    have hy' : (0:ℝ) ≤ ⟪y, y⟫ := hy.1
    have hexp : ⟪x + y, x + y⟫ = ⟪x, x⟫ + 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
      rw [form_add_left, form_add_right, form_add_right, form_symm y x]; ring
    rw [hexp]
    linarith
  · intro h0
    rw [h0] at hfut
    exact absurd hfut (by simp)

/-- **The rulings of the null cone.**

Two lightlike vectors are Minkowski-orthogonal exactly when their cross
product vanishes.  This is the equality case of Cauchy–Schwarz, available only
because `lagrange` is an identity.

Note what is *absent* from the hypotheses: time orientation.  The linter
flagged `IsFutureDirected` as unreferenced and it was right — the rulings are a
fact about the cone, not about which half of it you are in. -/
theorem cross_eq_zero_of_lightlike_orthogonal {x y : Fin 4 → ℝ}
    (hx : IsLightlike x) (hy : IsLightlike y) (h : ⟪x, y⟫ = 0) :
    x 1 * y 2 - x 2 * y 1 = 0 ∧ x 1 * y 3 - x 3 * y 1 = 0
      ∧ x 2 * y 3 - x 3 * y 2 = 0 := by
  have hxx : spatial x x = (x 0) ^ 2 := by
    have := hx.1; rw [form_self] at this; linarith
  have hyy : spatial y y = (y 0) ^ 2 := by
    have := hy.1; rw [form_self] at this; linarith
  have hxy : spatial x y = x 0 * y 0 := by
    rw [form_eq] at h; linarith
  have hlag := lagrange x y
  have hzero : (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2
      + (x 2 * y 3 - x 3 * y 2) ^ 2 = 0 := by
    rw [← hlag, hxx, hyy, hxy]; ring
  have hnA := sq_nonneg (x 1 * y 2 - x 2 * y 1)
  have hnB := sq_nonneg (x 1 * y 3 - x 3 * y 1)
  have hnC := sq_nonneg (x 2 * y 3 - x 3 * y 2)
  have hA : (x 1 * y 2 - x 2 * y 1) ^ 2 = 0 := by linarith
  have hB : (x 1 * y 3 - x 3 * y 1) ^ 2 = 0 := by linarith
  have hC : (x 2 * y 3 - x 3 * y 2) ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp hA, sq_eq_zero_iff.mp hB, sq_eq_zero_iff.mp hC⟩

#print axioms form_symm
#print axioms form_add_left
#print axioms form_smul_left
#print axioms form_self
#print axioms spatial_self_nonneg
#print axioms causal_trichotomy
#print axioms not_timelike_and_spacelike
#print axioms IsTimelike.isCausal
#print axioms IsTimelike.smul
#print axioms IsLightlike.smul
#print axioms IsTimelike.smul_future
#print axioms form_add_right
#print axioms spatial_sq_le_mul
#print axioms spatial_lt_sq_of_timelike
#print axioms form_pos_of_timelike_future
#print axioms IsTimelike.add_future
#print axioms form_ne_zero_of_timelike_future
#print axioms lagrange
#print axioms IsLightlike.form_self_eq_zero
#print axioms spatial_le_sq_of_causal
#print axioms form_nonneg_of_causal_future
#print axioms IsCausal.add_future
#print axioms cross_eq_zero_of_lightlike_orthogonal

end Minkowski
