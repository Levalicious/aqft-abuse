/-
# The causal order on Minkowski space

`Minkowski.lean` classifies **vectors** — timelike, null, spacelike, future-
directed — and proves the future cone convex.  It never defines a relation
between **points**, which is the interface everything downstream consumes:
CBC's consensus is stated over lightcone overlaps, and WFC over causal graphs
propagates along `x ≼ y`.

This file supplies it.  `x ≼ y` means `y - x` lies in the closed future cone,
and the three order axioms come out:

* reflexive, because `y - y = 0`;
* transitive, because the closed future cone is closed under addition —
  `IsCausal.add_future`, already proved;
* antisymmetric, because `v` and `-v` cannot both be future-directed.

So `Def_CausalSet`'s first three axioms hold.  The fourth, **local
finiteness**, is false here and must be: Alexandrov intervals in continuum
Minkowski space are infinite, and `segment_subset_interval` exhibits the
segment that makes them so.  That axiom is exactly what a sprinkling supplies.

The order is *not* registered as an instance on `Fin 4 → ℝ`, which already
carries the pointwise `Pi` order; shadowing it would break unrelated uses.  It
is packaged as `causalPartialOrder`, and as a `PartialOrder` on the synonym
`CausalSpace`.
-/

import AqftAbuse.Minkowski

namespace Minkowski

/-! ## The closed future cone, including the origin -/

/-- `v` lies in the **closed** future cone: causal and future-directed, or
zero.  Including `0` is what makes the induced relation reflexive. -/
def InFutureCone (v : Fin 4 → ℝ) : Prop :=
  v = 0 ∨ (IsCausal v ∧ IsFutureDirected v)

theorem inFutureCone_zero : InFutureCone (0 : Fin 4 → ℝ) := Or.inl rfl

/-- The closed future cone is closed under addition: `IsCausal.add_future`
with the zero cases handled. -/
theorem InFutureCone.add {v w : Fin 4 → ℝ} (hv : InFutureCone v)
    (hw : InFutureCone w) : InFutureCone (v + w) := by
  rcases hv with hv | ⟨hvc, hvf⟩
  · rw [hv, zero_add]; exact hw
  · rcases hw with hw | ⟨hwc, hwf⟩
    · rw [hw, add_zero]; exact Or.inr ⟨hvc, hvf⟩
    · exact Or.inr (IsCausal.add_future hvc hvf hwc hwf)

/-- Only `0` has its negative in the cone as well. -/
theorem InFutureCone.eq_zero_of_neg {v : Fin 4 → ℝ} (hv : InFutureCone v)
    (hn : InFutureCone (-v)) : v = 0 := by
  rcases hv with hv | ⟨-, hvf⟩
  · exact hv
  · rcases hn with hn | ⟨-, hnf⟩
    · exact neg_eq_zero.mp hn
    · have h1 : (0:ℝ) < v 0 := hvf
      have h2 : (0:ℝ) < (-v) 0 := hnf
      rw [Pi.neg_apply] at h2
      linarith

/-- Positive scalings stay in the cone. -/
theorem InFutureCone.smul {v : Fin 4 → ℝ} (hv : InFutureCone v) {c : ℝ}
    (hc : 0 ≤ c) : InFutureCone (c • v) := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · rw [← hc0, zero_smul]; exact inFutureCone_zero
  · rcases hv with hv | ⟨hvc, hvf⟩
    · rw [hv, smul_zero]; exact inFutureCone_zero
    · refine Or.inr ⟨⟨?_, ?_⟩, ?_⟩
      · have h := hvc.1
        rw [form_smul_left, form_symm, form_smul_left, form_symm]
        nlinarith [mul_self_nonneg c]
      · intro h0
        exact hvc.2 ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hcpos))
      · have h : (0:ℝ) < v 0 := hvf
        show (0:ℝ) < (c • v) 0
        rw [Pi.smul_apply, smul_eq_mul]
        positivity

/-! ## The causal order -/

/-- **`x ≼ y`**: `y - x` lies in the closed future cone. -/
def CausalLE (x y : Fin 4 → ℝ) : Prop := InFutureCone (y - x)

@[inherit_doc] scoped infix:50 " ≼ " => Minkowski.CausalLE

theorem causalLE_refl (x : Fin 4 → ℝ) : x ≼ x := by
  rw [CausalLE, sub_self]; exact inFutureCone_zero

theorem causalLE_trans {x y z : Fin 4 → ℝ} (hxy : x ≼ y) (hyz : y ≼ z) :
    x ≼ z := by
  have hsum : z - x = (y - x) + (z - y) := by abel
  rw [CausalLE, hsum]
  exact InFutureCone.add hxy hyz

theorem causalLE_antisymm {x y : Fin 4 → ℝ} (hxy : x ≼ y) (hyx : y ≼ x) :
    x = y := by
  have hneg : -(y - x) = x - y := by abel
  have h := InFutureCone.eq_zero_of_neg hxy (by rw [hneg]; exact hyx)
  exact (sub_eq_zero.mp h).symm

/-- **The causal order is a partial order.**

`Def_CausalSet`'s reflexivity, antisymmetry and transitivity, all three. -/
@[reducible] def causalPartialOrder : PartialOrder (Fin 4 → ℝ) where
  le := CausalLE
  lt := fun x y => CausalLE x y ∧ ¬ CausalLE y x
  le_refl := causalLE_refl
  le_trans := fun _ _ _ => causalLE_trans
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_antisymm := fun _ _ h h' => causalLE_antisymm h h'

/-- Minkowski space carrying the causal order rather than the pointwise one. -/
def CausalSpace : Type := Fin 4 → ℝ

instance : PartialOrder CausalSpace := causalPartialOrder

/-- Translation invariance: the order only sees differences. -/
theorem causalLE_add_right {x y : Fin 4 → ℝ} (h : x ≼ y) (v : Fin 4 → ℝ) :
    x + v ≼ y + v := by
  rw [CausalLE, show y + v - (x + v) = y - x by abel]
  exact h

/-! ## Alexandrov intervals, and the axiom that fails -/

/-- The **Alexandrov interval** `⟦x, y⟧ = {z | x ≼ z ≼ y}`, the causal
diamond.  `Def_CausalSet`'s local finiteness is the claim these are finite. -/
def interval (x y : Fin 4 → ℝ) : Set (Fin 4 → ℝ) := {z | x ≼ z ∧ z ≼ y}

theorem mem_interval_iff {x y z : Fin 4 → ℝ} :
    z ∈ interval x y ↔ x ≼ z ∧ z ≼ y := Iff.rfl

theorem left_mem_interval {x y : Fin 4 → ℝ} (h : x ≼ y) : x ∈ interval x y :=
  ⟨causalLE_refl x, h⟩

theorem right_mem_interval {x y : Fin 4 → ℝ} (h : x ≼ y) : y ∈ interval x y :=
  ⟨h, causalLE_refl y⟩

/-- Intervals nest along the order. -/
theorem interval_subset {x y x' y' : Fin 4 → ℝ} (hx : x' ≼ x) (hy : y ≼ y') :
    interval x y ⊆ interval x' y' := by
  rintro z ⟨h₁, h₂⟩
  exact ⟨causalLE_trans hx h₁, causalLE_trans h₂ hy⟩

/-- **Local finiteness fails, and must.**

The whole segment from `x` to `y` lies in `⟦x, y⟧`, so in *continuum* Minkowski
space the interval is infinite whenever `x ≺ y`.  The three order axioms are
therefore all of `Def_CausalSet` that continuum spacetime satisfies — local
finiteness is precisely what a sprinkling is for. -/
theorem segment_subset_interval {x y : Fin 4 → ℝ} (h : x ≼ y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ interval x y := by
  constructor
  · show InFutureCone (x + t • (y - x) - x)
    rw [show x + t • (y - x) - x = t • (y - x) by abel]
    exact InFutureCone.smul h ht0
  · show InFutureCone (y - (x + t • (y - x)))
    rw [show y - (x + t • (y - x)) = (1 - t) • (y - x) by
      rw [sub_smul, one_smul]; abel]
    exact InFutureCone.smul h (by linarith)

#print axioms inFutureCone_zero
#print axioms InFutureCone.add
#print axioms InFutureCone.eq_zero_of_neg
#print axioms InFutureCone.smul
#print axioms causalLE_refl
#print axioms causalLE_trans
#print axioms causalLE_antisymm
#print axioms causalLE_add_right
#print axioms mem_interval_iff
#print axioms left_mem_interval
#print axioms right_mem_interval
#print axioms interval_subset
#print axioms segment_subset_interval

end Minkowski
