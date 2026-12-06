/-
# A concrete CGMA net: the two Minkowski wedges

`CGMA.lean` is parameterised over an **opaque** index type with no structure.
That made its theorems cheap but left the obvious question unanswered: is the
condition inhabited by anything real?  This answers it.

The net is the two-wedge system.  Index `Bool` picks left or right, the
"algebras" are the wedges themselves as point sets, and the modular involution
is the **geometric wedge reflection**

  `θ_R(x) = (-x⁰, -x¹, x², x³)`

which is Bisognano–Wichmann's `J` stripped of its PCT part.  It is an
involution, and it **swaps the two wedges** — so the CGMA stability condition
holds with `W₁ ∘ W₂` being the other wedge, and `circ_circ`,
`circ_left_bijective`, `reflection` and the rest all specialise to this net.

One deliberate choice.  `CGMAWithCommutant`'s `conj_self` wants `J ℜ(W) J` to
be the commutant, and here the commutant operation *is* the reflection — not
the point-set `causalCompl`.  That is forced: `Wedge.lean` proves
`causalCompl rightWedge ≠ leftWedge`, because the edge `{x⁰ = x¹ = 0}` is
spacelike to the whole wedge and lies in neither.  Taking the reflection as the
involution is exactly the combinatorial repair AQFT makes, and this instance is
where that repair becomes load-bearing rather than a remark.
-/

import AqftAbuse.CGMA
import AqftAbuse.Wedge

namespace Minkowski

/-! ## The wedge reflection -/

/-- `θ_R(x) = (-x⁰, -x¹, x², x³)`: reflection in the edge of the standard
wedge.  Bisognano–Wichmann's modular conjugation without the PCT factor. -/
def wedgeReflect (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i.val < 2 then -x i else x i

@[simp] theorem wedgeReflect_zero (x : Fin 4 → ℝ) : wedgeReflect x 0 = -x 0 := by
  simp [wedgeReflect]

@[simp] theorem wedgeReflect_one (x : Fin 4 → ℝ) : wedgeReflect x 1 = -x 1 := by
  simp [wedgeReflect]

/-- `θ_R` is an involution. -/
theorem wedgeReflect_involutive : Function.Involutive wedgeReflect := by
  intro x
  funext i
  by_cases h : i.val < 2 <;> simp [wedgeReflect, h]

/-- **`θ_R` carries the right wedge into the left.** -/
theorem wedgeReflect_mem_leftWedge {x : Fin 4 → ℝ} (hx : x ∈ rightWedge) :
    wedgeReflect x ∈ leftWedge := by
  rw [mem_rightWedge_iff] at hx
  rw [mem_leftWedge_iff, wedgeReflect_zero, wedgeReflect_one, abs_neg, neg_neg]
  exact hx

/-- And the left wedge into the right. -/
theorem wedgeReflect_mem_rightWedge {x : Fin 4 → ℝ} (hx : x ∈ leftWedge) :
    wedgeReflect x ∈ rightWedge := by
  rw [mem_leftWedge_iff] at hx
  rw [mem_rightWedge_iff, wedgeReflect_zero, wedgeReflect_one, abs_neg]
  exact hx

/-- The reflection acting on sets. -/
def reflectSet (S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) := wedgeReflect '' S

theorem reflectSet_involutive : Function.Involutive reflectSet := by
  intro S
  rw [reflectSet, reflectSet, Set.image_image]
  have hid : (fun x => wedgeReflect (wedgeReflect x)) = id :=
    funext wedgeReflect_involutive
  rw [hid, Set.image_id]

/-- **`θ_R` swaps the wedges**, as sets. -/
theorem reflectSet_rightWedge : reflectSet rightWedge = leftWedge := by
  apply Set.eq_of_subset_of_subset
  · rintro y ⟨x, hx, rfl⟩
    exact wedgeReflect_mem_leftWedge hx
  · intro y hy
    refine ⟨wedgeReflect y, wedgeReflect_mem_rightWedge hy, ?_⟩
    exact wedgeReflect_involutive y

theorem reflectSet_leftWedge : reflectSet leftWedge = rightWedge := by
  have h := reflectSet_rightWedge
  calc reflectSet leftWedge = reflectSet (reflectSet rightWedge) := by rw [h]
    _ = rightWedge := reflectSet_involutive rightWedge

/-! ## The wedges are distinct -/

theorem rightWedge_ne_leftWedge : rightWedge ≠ leftWedge := by
  intro h
  have hmem : (fun i => if i.val = 1 then (1:ℝ) else 0) ∈ rightWedge := by
    rw [mem_rightWedge_iff]
    norm_num
  rw [h, mem_leftWedge_iff] at hmem
  norm_num at hmem

/-! ## The net -/

/-- The two-wedge index: `false` is left, `true` is right. -/
def wedgeOf : Bool → Set (Fin 4 → ℝ)
  | false => leftWedge
  | true => rightWedge

theorem wedgeOf_injective : Function.Injective wedgeOf := by
  intro a b hab
  cases a <;> cases b <;> simp_all [wedgeOf]
  · exact (rightWedge_ne_leftWedge hab.symm).elim
  · exact (rightWedge_ne_leftWedge hab).elim

theorem reflectSet_wedgeOf (b : Bool) : reflectSet (wedgeOf b) = wedgeOf (!b) := by
  cases b
  · simpa [wedgeOf] using reflectSet_leftWedge
  · simpa [wedgeOf] using reflectSet_rightWedge

/-- **A concrete CGMA net.**

The two Minkowski wedges, with the geometric reflection as the modular
involution.  Every theorem in `CGMA.lean` now has a witness that it is about
something. -/
def wedgeCGMA : AqftAbuse.CGMA Bool (Set (Fin 4 → ℝ)) where
  alg := wedgeOf
  alg_inj := wedgeOf_injective
  conj := fun _ => reflectSet
  conj_involutive := fun _ => reflectSet_involutive
  stable := fun _ w₂ => ⟨!w₂, reflectSet_wedgeOf w₂⟩

/-- On this net, `∘` is the wedge swap. -/
theorem wedgeCGMA_circ (b₁ b₂ : Bool) : wedgeCGMA.circ b₁ b₂ = !b₂ :=
  wedgeCGMA.circ_eq_of_conj (reflectSet_wedgeOf b₂)

/-- So `circ_circ` specialises to `!!b = b`. -/
theorem wedgeCGMA_circ_circ (b₁ b₂ : Bool) :
    wedgeCGMA.circ b₁ (wedgeCGMA.circ b₁ b₂) = b₂ := wedgeCGMA.circ_circ b₁ b₂

/-- **With the commutant.**

`conj_self` holds because the commutant operation *is* the reflection.  Using
the point-set `causalCompl` instead would fail: `Wedge.lean` proves
`causalCompl rightWedge ≠ leftWedge`, the edge lying in neither wedge. -/
def wedgeCGMAWithCommutant : AqftAbuse.CGMAWithCommutant Bool (Set (Fin 4 → ℝ)) where
  toCGMA := wedgeCGMA
  commutant := reflectSet
  conj_self := fun _ => rfl

/-- Each wedge's complement in this net is the other wedge — wedge duality,
holding because the involution is combinatorial. -/
theorem wedgeCGMA_compl (b : Bool) : wedgeCGMAWithCommutant.compl b = !b :=
  wedgeCGMA_circ b b

#print axioms wedgeReflect_involutive
#print axioms reflectSet_rightWedge
#print axioms reflectSet_leftWedge
#print axioms rightWedge_ne_leftWedge
#print axioms wedgeOf_injective
#print axioms wedgeCGMA_circ
#print axioms wedgeCGMA_circ_circ
#print axioms wedgeCGMA_compl

/-! ## Borchers: the containment, no longer dropped

`Borchers.lean` states the relation with the rate as a free parameter and
**drops BDFS's containment condition `W₀ + ℓ ⊆ W₀` entirely**, so every
statement there is uniform in `ℓ`.  That was the honest thing to do at the
time, because nothing abstract could say which `ℓ` qualify.  `Wedge.lean` then
proved exactly which do.  This wires the two together.

`WedgeTranslation` packages a null direction that genuinely preserves the
wedge, and `lightlike_closure_iff` shows the only such future-directed null
directions are the single ray `(a, a, 0, 0)`.  So the containment is now a
*field with a witness* rather than an omission. -/

/-- A translation preserving the right wedge: a future-directed lightlike
vector along the wedge's edge generator. -/
structure WedgeTranslation where
  /-- The displacement. -/
  vec : Fin 4 → ℝ
  /-- It is lightlike. -/
  lightlike : IsLightlike vec
  /-- And future-directed. -/
  future : IsFutureDirected vec
  /-- And along the edge generator, which `lightlike_closure_iff` shows is
  forced. -/
  edge : vec 1 = vec 0 ∧ vec 2 = 0 ∧ vec 3 = 0

namespace WedgeTranslation

variable (ℓ : WedgeTranslation)

/-- **The containment `W_R + ℓ ⊆ W_R`**, which `Borchers.lean` had to assume
away. -/
theorem translate_subset :
    (fun x => x + ℓ.vec) '' rightWedge ⊆ rightWedge :=
  rightWedge_translate_subset ℓ.lightlike ℓ.future ℓ.edge

/-- Pointwise form. -/
theorem mem_of_mem {x : Fin 4 → ℝ} (hx : x ∈ rightWedge) :
    x + ℓ.vec ∈ rightWedge :=
  rightWedge_add_lightlike ℓ.lightlike ℓ.future ℓ.edge hx

/-- The displacement is determined by its time component: `ℓ = (a, a, 0, 0)`
with `a = ℓ⁰ > 0`.  So the admissible translations really are a single ray. -/
theorem vec_eq (i : Fin 4) :
    ℓ.vec i = if i.val < 2 then ℓ.vec 0 else 0 := by
  obtain ⟨h1, h2, h3⟩ := ℓ.edge
  match i with
  | 0 => simp
  | 1 => simpa using h1
  | 2 => simpa using h2
  | 3 => simpa using h3

theorem time_pos : 0 < ℓ.vec 0 := ℓ.future

/-- Positive multiples of an admissible translation are admissible: the ray is
closed under scaling. -/
def smul {c : ℝ} (hc : 0 < c) : WedgeTranslation where
  vec := c • ℓ.vec
  lightlike := ℓ.lightlike.smul (ne_of_gt hc)
  future := ℓ.future.smul hc
  edge := by
    obtain ⟨h1, h2, h3⟩ := ℓ.edge
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, h1, h2, h3, mul_zero]

@[simp] theorem smul_vec {c : ℝ} (hc : 0 < c) :
    (ℓ.smul hc).vec = c • ℓ.vec := rfl

end WedgeTranslation

/-- A witness that admissible translations exist: `(1, 1, 0, 0)`. -/
def edgeGenerator : WedgeTranslation where
  vec := fun i => if i.val < 2 then 1 else 0
  lightlike := by
    constructor
    · show ⟪_, _⟫ = 0
      rw [form_self]
      simp only [spatial]
      norm_num
    · intro h
      have := congrFun h 0
      norm_num at this
  future := by show (0:ℝ) < _; norm_num
  edge := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

#print axioms WedgeTranslation.translate_subset
#print axioms WedgeTranslation.mem_of_mem
#print axioms WedgeTranslation.vec_eq
#print axioms WedgeTranslation.smul_vec
#print axioms edgeGenerator

end Minkowski
