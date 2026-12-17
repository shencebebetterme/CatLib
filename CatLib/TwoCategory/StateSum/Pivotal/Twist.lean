/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:50:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition

/-! # Comparing the two ways to turn an open strand

In Douglas–Reutter §2.2 the surface ribbon condition compares twists
obtained by moving a bend past the object dual. Here the oppositely
directed strand is `r`, the object mate of the adjoint. The two maps
between `p*` and `r` are ordinary mates of an open cup and an open cap.
Their cancellation is enough to rotate a closed coupon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Ambi
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y : B} {p : X ⟶ Y} {r : Y ⟶ X}
    (a : Ambi p) (U : 𝟙 Y ⟶ r ≫ p) (C : r ≫ p ⟶ 𝟙 Y)

/-- Bend the outgoing leg of a cup, giving `p* ⟶ r`. -/
def over : a.star ⟶ r := (λ_ _).inv ≫ a.back.homEquiv₂.symm U

/-- Bend the incoming leg of a cap, giving `r ⟶ p*`. -/
def under : r ⟶ a.star := a.out.homEquiv₂ C ≫ (λ_ _).hom

/-- Unbending the first twist recovers the original cup. -/
theorem unit_over : a.back.unit ≫ a.over U ▷ p = U := by
  refine Eq.trans ?_ (a.back.homEquiv₂.apply_symm_apply U)
  rw [Bicategory.Adjunction.homEquiv₂_apply, over]
  bicategory

/-- Unbending the second twist recovers the original cap. -/
theorem under_counit : a.under C ▷ p ≫ a.out.counit = C := by
  refine Eq.trans ?_ (a.out.homEquiv₂.symm_apply_apply C)
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply, under]
  bicategory

/-- Cancellation of the open twists implies invariance of the closed
strand with any coupon inserted. -/
theorem right_of_twists (ribbon : a.over U ≫ a.under C = 𝟙 a.star) (u : p ⟶ p) :
    U ≫ r ◁ u ≫ C = a.right u := by
  calc
    _ = (a.back.unit ≫ a.over U ▷ p) ≫ r ◁ u ≫ (a.under C ▷ p ≫ a.out.counit) := by
      rw [unit_over, under_counit]
    _ = _ := by
      simp only [Category.assoc, ← whisker_exchange_assoc, right]
      rw [← Category.assoc (a.over U ▷ p), ← comp_whiskerRight, ribbon, id_whiskerRight,
        Category.id_comp]

variable (b : Ambi r) (V : 𝟙 X ⟶ p ≫ r)

/-- The surface ribbon equation in adjoint coordinates. Here `p = f#`,
`r = (f*)#` and the domain of each twist is the planar adjoint of the
opposite object mate. The two twists are compared by taking a mate. -/
def Ribbon : Prop :=
  a.over U = conjugateEquiv a.out b.back (b.over V)

variable {a U b V C}

/-- The ribbon equation identifies the transported unit with the
planar unit followed by the twist. -/
theorem Ribbon.unit (h : a.Ribbon U b V) : a.out.unit ≫ p ◁ a.over U = V := by
  rw [show a.over U = _ from h]
  exact (b.flip.cup a (b.over V)).symm.trans (b.unit_over V)

/-- A single triangle for the transported unit and counit turns
the open ribbon equation into cancellation of opposite twists. -/
theorem Ribbon.cancel (h : a.Ribbon U b V)
    (zig : leftZigzag V C = (λ_ p).hom ≫ (ρ_ p).inv) :
    a.over U ≫ a.under C = 𝟙 a.star := by
  apply (conjugateEquiv a.out a.out).symm.injective
  have e : (conjugateEquiv a.out a.out).symm (𝟙 a.star) = 𝟙 p :=
    (Equiv.symm_apply_eq _).mpr (conjugateEquiv_id a.out).symm
  rw [e, conjugateEquiv_symm_apply']
  calc
    _ = (λ_ p).inv ≫ leftZigzag V C ≫ (ρ_ p).hom := by
      conv_rhs => rw [← h.unit, ← a.under_counit C]
      simp only [leftZigzag, bicategoricalComp]
      bicategory
    _ = _ := by rw [zig]; simp

end CatLib.TwoCategory.StateSum.Ambi
