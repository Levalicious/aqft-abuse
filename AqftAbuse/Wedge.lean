/-
# The standard right wedge, and which null translations preserve it

BDFS's Borchers relation is stated for a future-directed lightlike `ℓ` with
`W₀ + ℓ ⊆ W₀`.  `Borchers.lean` takes that containment as an abstract
hypothesis and in fact drops it entirely; this file supplies the concrete fact
for the standard right wedge

  `W_R = {x | |x⁰| < x¹}`

Two results.  First, the translations preserving `W_R` are the vectors in its
closure, and the proof is the ordinary triangle inequality — no Lorentzian
input at all.  Second, and this is the content: among **future-directed
lightlike** vectors, `|ℓ⁰| ≤ ℓ¹` forces `ℓ = (a, a, 0, 0)` with `a > 0`.

So the null directions translating the wedge into itself are not a family but a
single ray — one edge generator.  That is the geometric fact `BorchersScaling`
is parameterised over, and it is why the Borchers relation carries one `ℓ` and
one rate rather than a cone's worth.

Depends only on `Minkowski.lean`, which depends only on Mathlib.  Nothing AQFT
reaches in here, so the chain stays extractable.
-/

import AqftAbuse.Minkowski

namespace Minkowski

/-! ## The wedge -/

/-- The standard right wedge `W_R = {x | |x⁰| < x¹}`. -/
def rightWedge : Set (Fin 4 → ℝ) := {x | |x 0| < x 1}

theorem mem_rightWedge_iff (x : Fin 4 → ℝ) : x ∈ rightWedge ↔ |x 0| < x 1 := Iff.rfl

/-! ## Translations preserving the wedge -/

/-- **The wedge is translation-stable in the directions of its own closure.**

Pure triangle inequality: nothing Lorentzian is used here. -/
theorem mem_rightWedge_add {x l : Fin 4 → ℝ} (hx : x ∈ rightWedge)
    (hl : |l 0| ≤ l 1) : x + l ∈ rightWedge := by
  rw [mem_rightWedge_iff] at hx ⊢
  calc |(x + l) 0| = |x 0 + l 0| := by rw [Pi.add_apply]
    _ ≤ |x 0| + |l 0| := abs_add_le _ _
    _ < x 1 + l 1 := by linarith
    _ = (x + l) 1 := by rw [Pi.add_apply]

/-- The wedge is a cone. -/
theorem smul_mem_rightWedge {x : Fin 4 → ℝ} (hx : x ∈ rightWedge) {c : ℝ}
    (hc : 0 < c) : c • x ∈ rightWedge := by
  rw [mem_rightWedge_iff] at hx ⊢
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos hc]
  exact mul_lt_mul_of_pos_left hx hc

/-- And convex. -/
theorem add_mem_rightWedge {x y : Fin 4 → ℝ} (hx : x ∈ rightWedge)
    (hy : y ∈ rightWedge) : x + y ∈ rightWedge :=
  mem_rightWedge_add hx (le_of_lt hy)

/-! ## Which null directions qualify

Here the Lorentzian structure enters, and it is restrictive. -/

/-- **The null translations preserving `W_R` form a single ray.**

For a future-directed lightlike `ℓ`, lying in the wedge's closure forces
`ℓ = (a, a, 0, 0)` with `a = ℓ⁰ > 0`.  The null condition
`(ℓ⁰)² = (ℓ¹)² + (ℓ²)² + (ℓ³)²` collides with `ℓ⁰ ≤ ℓ¹` and leaves no room. -/
theorem lightlike_closure_iff {l : Fin 4 → ℝ} (hl : IsLightlike l)
    (hf : IsFutureDirected l) :
    |l 0| ≤ l 1 ↔ (l 1 = l 0 ∧ l 2 = 0 ∧ l 3 = 0) := by
  have hpos : (0:ℝ) < l 0 := hf
  have hnull : (l 0) ^ 2 = (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 := by
    have h := hl.1
    rw [form_self] at h
    simp only [spatial] at h
    nlinarith
  have habs : |l 0| = l 0 := abs_of_pos hpos
  constructor
  · intro h
    rw [habs] at h
    have h2 : (l 2) ^ 2 = 0 := by nlinarith [sq_nonneg (l 2), sq_nonneg (l 3)]
    have h3 : (l 3) ^ 2 = 0 := by nlinarith [sq_nonneg (l 2), sq_nonneg (l 3)]
    refine ⟨?_, sq_eq_zero_iff.mp h2, sq_eq_zero_iff.mp h3⟩
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    rw [habs, h1]

/-- **The edge generators translate the wedge into itself.**

A future-directed lightlike `ℓ` of the form `(a, a, 0, 0)` carries `W_R` into
`W_R`.  This is BDFS's `W₀ + ℓ ⊆ W₀`, made concrete. -/
theorem rightWedge_add_lightlike {l : Fin 4 → ℝ} (hl : IsLightlike l)
    (hf : IsFutureDirected l) (h : l 1 = l 0 ∧ l 2 = 0 ∧ l 3 = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ rightWedge) : x + l ∈ rightWedge :=
  mem_rightWedge_add hx ((lightlike_closure_iff hl hf).mpr h)

/-- Restated as the set inclusion BDFS write. -/
theorem rightWedge_translate_subset {l : Fin 4 → ℝ} (hl : IsLightlike l)
    (hf : IsFutureDirected l) (h : l 1 = l 0 ∧ l 2 = 0 ∧ l 3 = 0) :
    (fun x => x + l) '' rightWedge ⊆ rightWedge := by
  rintro y ⟨x, hx, rfl⟩
  exact rightWedge_add_lightlike hl hf h hx

/-! ## The left wedge, and what duality actually says

`W_L = {x | |x⁰| < -x¹}` is the opposite wedge.  Wedge duality is usually
quoted as `W_R' = W_L`, and one direction is straightforward.  The other is
**false as literally stated**, and the counterexample is the origin.

Every point of `W_R` is spacelike, and for `x ∈ W_R`, `y ∈ W_L` the difference
`x - y` again lies in `W_R`, hence is spacelike — so `W_L ⊆ W_R'`.  But the
*edge* `{x⁰ = x¹ = 0}` is also spacelike to all of `W_R`, and it lies in
neither wedge.  Taking `y = 0`: every `x ∈ W_R` is spacelike, so `0 ∈ W_R'`,
while `0 ∈ W_L` would need `0 < 0`.

So the set of points spacelike to all of `W_R` strictly contains `W_L`.  The
textbook identity holds for open regions modulo the edge, not as an equality of
point sets.  This is a decent reason why AQFT fixes the wedge involution
*combinatorially* — exactly as `CGMAWithCommutant` does, where `W ∘ W = W'` is
defined by the modular conjugation rather than computed from points, and the
edge never arises. -/

/-- The standard left wedge `W_L = {x | |x⁰| < -x¹}`. -/
def leftWedge : Set (Fin 4 → ℝ) := {x | |x 0| < -x 1}

theorem mem_leftWedge_iff (x : Fin 4 → ℝ) : x ∈ leftWedge ↔ |x 0| < -x 1 := Iff.rfl

/-- Spacelike separation. -/
def SpacelikeSep (x y : Fin 4 → ℝ) : Prop := IsSpacelike (x - y)

/-- The causal complement: points spacelike to everything in `S`. -/
def causalCompl (S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {y | ∀ x ∈ S, SpacelikeSep x y}

/-- **Every point of the wedge is spacelike.**

The `x²`, `x³` components are irrelevant: `(x⁰)² < (x¹)²` already settles it,
and the remaining terms only make `⟪x,x⟫` smaller. -/
theorem isSpacelike_of_mem_rightWedge {x : Fin 4 → ℝ} (hx : x ∈ rightWedge) :
    IsSpacelike x := by
  rw [mem_rightWedge_iff] at hx
  have h0 : (x 0) ^ 2 < (x 1) ^ 2 := by
    have := abs_nonneg (x 0)
    have hsq : (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
    nlinarith
  show ⟪x, x⟫ < 0
  rw [form_self]
  simp only [spatial]
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]

/-- The difference of a right-wedge point and a left-wedge point is again in
the right wedge. -/
theorem sub_mem_rightWedge {x y : Fin 4 → ℝ} (hx : x ∈ rightWedge)
    (hy : y ∈ leftWedge) : x - y ∈ rightWedge := by
  rw [mem_rightWedge_iff] at hx
  rw [mem_leftWedge_iff] at hy
  rw [mem_rightWedge_iff]
  have htri : |x 0 - y 0| ≤ |x 0| + |y 0| := by
    rw [sub_eq_add_neg]
    calc |x 0 + -y 0| ≤ |x 0| + |-y 0| := abs_add_le _ _
      _ = |x 0| + |y 0| := by rw [abs_neg]
  calc |(x - y) 0| = |x 0 - y 0| := by rw [Pi.sub_apply]
    _ ≤ |x 0| + |y 0| := htri
    _ < x 1 + -y 1 := by linarith
    _ = (x - y) 1 := by rw [Pi.sub_apply]; ring

/-- **One direction of wedge duality**: the left wedge is causally disjoint
from the right wedge. -/
theorem leftWedge_subset_causalCompl :
    leftWedge ⊆ causalCompl rightWedge := by
  intro y hy x hx
  exact isSpacelike_of_mem_rightWedge (sub_mem_rightWedge hx hy)

/-- The origin is spacelike to the whole right wedge — it sits on the edge. -/
theorem zero_mem_causalCompl_rightWedge :
    (0 : Fin 4 → ℝ) ∈ causalCompl rightWedge := by
  intro x hx
  have h : IsSpacelike x := isSpacelike_of_mem_rightWedge hx
  show IsSpacelike (x - 0)
  rwa [sub_zero]

theorem zero_not_mem_leftWedge : (0 : Fin 4 → ℝ) ∉ leftWedge := by
  rw [mem_leftWedge_iff]
  simp

/-- **Wedge duality is not an equality of point sets.**

`W_R'` strictly contains `W_L`; the origin, on the wedge's edge, is spacelike
to all of `W_R` and in neither wedge.  The textbook identity needs open regions
modulo the edge. -/
theorem causalCompl_rightWedge_ne_leftWedge :
    causalCompl rightWedge ≠ leftWedge := by
  intro h
  exact zero_not_mem_leftWedge (h ▸ zero_mem_causalCompl_rightWedge)

#print axioms mem_rightWedge_iff
#print axioms mem_rightWedge_add
#print axioms smul_mem_rightWedge
#print axioms add_mem_rightWedge
#print axioms lightlike_closure_iff
#print axioms rightWedge_add_lightlike
#print axioms rightWedge_translate_subset
#print axioms mem_leftWedge_iff
#print axioms isSpacelike_of_mem_rightWedge
#print axioms sub_mem_rightWedge
#print axioms leftWedge_subset_causalCompl
#print axioms zero_mem_causalCompl_rightWedge
#print axioms causalCompl_rightWedge_ne_leftWedge

end Minkowski
