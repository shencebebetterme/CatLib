/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:21:13 +08:00
-/
module

public import CatLib.TensorCategory.Extension.LiftIsomorphism

/-! # Classification with varying action functors

For an outer action `ρ`, realizing coherent comparisons on any chosen
representatives `T_g` gives precisely the isomorphism classes of all
braided categorical lifts of `ρ`. Thus the second cohomology classifies
the actual lifts, even when their underlying functors differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type (max u v)} [Group G]
  {ρ : G →* BraidedAutEquivClass k C} (R : Representatives ρ)

/-- Isomorphism classes of all actual braided categorical actions lifting `ρ`. -/
abbrev LiftClasses (ρ : G →* BraidedAutEquivClass k C) := Quotient (Lift.isomorphism ρ)

/-- Replace the functors of a lift by `R` by conjugating its multiplication
maps. The defect is unchanged, so the new comparisons are associative. -/
def Lift.onRepresentatives (L : Lift ρ) : R.Coherent := by
  let u := R.change L.representatives
  refine ⟨u.pull L.comparisons, (u.pull L.comparisons).associative_iff.mpr ?_⟩
  intro a b c
  rw [u.pull_defect]
  exact L.comparisons.associative_iff.mp L.associative a b c

/-- Realizing the conjugated comparisons recovers the input lift up to
an isomorphism of actions. -/
theorem Lift.onRepresentatives_isomorphic (L : Lift ρ) :
    (L.onRepresentatives R).lift.Isomorphic L := by
  let u := R.change L.representatives
  let v : (L.onRepresentatives R).lift.representatives.Change L.representatives :=
    { iso := u.iso, monoidal := u.monoidal }
  exact ⟨v,u.square_pull L.comparisons⟩

namespace Representatives
open Coherent

/-- With the functors fixed, isomorphism of lifts is exactly the
equivalence relation given by the multiplication and unit squares. -/
theorem isomorphic_lift_iff (m n : R.Coherent) :
    m.lift.Isomorphic n.lift ↔ m.val.Isomorphic n.val := by
  constructor
  · rintro ⟨u,h⟩
    let v : R.Change R := { iso := u.iso, monoidal := u.monoidal }
    have j : m.val.Multiplicative n.val v := h
    exact ⟨v,j,j.unit m.property n.property⟩
  · rintro ⟨u,h,_⟩
    let v : m.lift.representatives.Change n.lift.representatives :=
      { iso := u.iso, monoidal := u.monoidal }
    exact ⟨v,h⟩

/-- Realization identifies fixed-representative classes with all action classes.
This bijection exists even if both sets are empty. -/
def realizationEquiv : Quotient (isomorphism R) ≃ LiftClasses ρ := by
  let f : Quotient (isomorphism R) → LiftClasses ρ :=
    Quotient.map Coherent.lift (fun m n => (R.isomorphic_lift_iff m n).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun m n h => ?_
    exact Quotient.sound ((R.isomorphic_lift_iff m n).mp (Quotient.exact h))
  · intro x
    refine Quotient.inductionOn x fun L => ?_
    exact ⟨Quotient.mk _ (L.onRepresentatives R), Quotient.sound (L.onRepresentatives_isomorphic R)⟩

@[simp] theorem realizationEquiv_mk (m : R.Coherent) :
    R.realizationEquiv (Quotient.mk (isomorphism R) m) =
      Quotient.mk (Lift.isomorphism ρ) m.lift := rfl

@[simp] theorem realizationEquiv_symm_mk (L : Lift ρ) :
    R.realizationEquiv.symm (Quotient.mk (Lift.isomorphism ρ) L) =
      Quotient.mk (isomorphism R) (L.onRepresentatives R) :=
  R.realizationEquiv.symm_apply_eq.mpr (Quotient.sound (L.onRepresentatives_isomorphic R)).symm

end Representatives

namespace Lift
variable (L : Lift ρ)

/-- Choosing an actual lift as origin identifies all lift classes with
`H²(G, Aut⊗(𝟭 C))`. The action functors are allowed to vary. -/
def classification : LiftClasses ρ ≃ groupCohomology (twistedCoefficients (coefficients ρ)) 2 :=
  (BraidedAutEquivClass.representatives ρ).realizationEquiv.symm.trans
    (L.onRepresentatives (BraidedAutEquivClass.representatives ρ)).classification

/-- The class of `M` relative to `L` is the two-cocycle ratio after a
simultaneous change to the same representative functors. -/
theorem classification_mk (M : Lift ρ) :
    L.classification (Quotient.mk (isomorphism ρ) M) =
      (L.onRepresentatives (BraidedAutEquivClass.representatives ρ)).coordinate
        (M.onRepresentatives (BraidedAutEquivClass.representatives ρ)) := by
  rw [classification, Equiv.trans_apply, Representatives.realizationEquiv_symm_mk]
  rfl

@[simp] theorem classification_self : L.classification (Quotient.mk (isomorphism ρ) L) = 0 := by
  rw [classification_mk, Representatives.Coherent.coordinate_self]

/-- Changing the origin adds the relative cohomology class of the two lifts. -/
theorem classification_add (M N : Lift ρ) :
    L.classification (Quotient.mk (isomorphism ρ) M) +
      M.classification (Quotient.mk (isomorphism ρ) N) =
        L.classification (Quotient.mk (isomorphism ρ) N) := by
  simp only [classification_mk]
  exact Representatives.Coherent.coordinate_add ..

end Lift
end CatLib.BraidedAutEquivClass
