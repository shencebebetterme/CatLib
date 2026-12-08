module

public import CatLib.FusionCategory.Center.Trace

/-! # The twist on the induced tensor unit

For a pivotal category, the Drinfeld map on a central object is natural
against every underlying morphism to the tensor unit. Under the forgetful
adjunction this proves the twist identity on the induced tensor unit used
in §3 of the rank-two paper (Ostrik, Theorem 2.5).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Contract the half-braiding with evaluation, then take the adjoint
transpose. This is the underlying Drinfeld morphism of a central object. -/
def centerDrinfeld (X : Center C) : X.1 ⟶ ((X.1ᘁ : C)ᘁ : C) :=
  tensorRightHomEquiv X.1 (X.1ᘁ) ((X.1ᘁ : C)ᘁ) (𝟙_ C)
    ((X.2.β (X.1ᘁ)).hom ≫ ε_ X.1 (X.1ᘁ)) ≫ (λ_ _).hom

theorem centerDrinfeld_evaluation (X : Center C) :
    centerDrinfeld X ▷ (X.1ᘁ : C) ≫ ε_ (X.1ᘁ : C) ((X.1ᘁ : C)ᘁ) =
      (X.2.β (X.1ᘁ)).hom ≫ ε_ X.1 (X.1ᘁ) := by
  apply (tensorRightHomEquiv _ (X.1ᘁ) ((X.1ᘁ : C)ᘁ) _).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [centerDrinfeld]

omit [RightRigidCategory C] in
/-- The half-braiding of a central object with the tensor unit is the
canonical composite of the two unit constraints. -/
theorem halfBraiding_unit (X : Center C) :
    (X.2.β (𝟙_ C)).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
  calc
    _ = (β_ X (𝟙_ (Center C))).hom.f := rfl
    _ = _ := by
      rw [braiding_tensorUnit_right, Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f]

omit [RightRigidCategory C] in
private theorem halfBraiding_comm_of_iso_unit {X Y : Center C} (f : X.1 ⟶ Y.1)
    {W : C} (e : W ≅ 𝟙_ C) :
    (X.2.β W).hom ≫ W ◁ f = (f ▷ W) ≫ (Y.2.β W).hom := by
  have h : (X.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ f =
      (f ▷ (𝟙_ C)) ≫ (Y.2.β (𝟙_ C)).hom := by
    rw [halfBraiding_unit, halfBraiding_unit]
    apply (cancel_mono (λ_ Y.1).hom).mp
    simp only [Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, rightUnitor_naturality]
  apply (cancel_mono (e.hom ▷ Y.1)).mp
  simp only [Category.assoc]
  rw [whisker_exchange e.hom f, ← X.2.naturality_assoc, h,
    whisker_exchange_assoc, Y.2.naturality]

private theorem centerDrinfeld_naturality_of_comm {X Y : Center C} (f : X.1 ⟶ Y.1)
    (comm : (X.2.β (Y.1ᘁ)).hom ≫ (Y.1ᘁ : C) ◁ f = (f ▷ (Y.1ᘁ : C)) ≫ (Y.2.β (Y.1ᘁ)).hom) :
    centerDrinfeld X ≫ (doubleDual C).map f = f ≫ centerDrinfeld Y := by
  change centerDrinfeld X ≫ rightAdjointMate (rightAdjointMate f) = _
  apply (cancel_mono (λ_ ((Y.1ᘁ : C)ᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation, ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  congr 1
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc (centerDrinfeld X) (rightAdjointMate f), centerDrinfeld_evaluation,
    X.2.naturality_assoc, rightAdjointMate_comp_evaluation, ← Category.assoc, comm, Category.assoc,
    ← centerDrinfeld_evaluation Y, comp_whiskerRight, Category.assoc]

/-- The Drinfeld map intertwines the double dual of any map from the
underlying object to the unit, even when the map need not lift to the center. -/
theorem centerDrinfeld_naturality_to_unit (X : Center C) (f : X.1 ⟶ 𝟙_ C) :
    centerDrinfeld X ≫ (doubleDual C).map f = f ≫ centerDrinfeld (𝟙_ (Center C)) := by
  apply centerDrinfeld_naturality_of_comm (Y := 𝟙_ (Center C))
  let U : Center C := 𝟙_ (Center C)
  let e : (U.1ᘁ : C) ≅ 𝟙_ C :=
    rightDualIso (X := U.1) HasRightDual.exact (exactPairingUnit (C := C))
  exact halfBraiding_comm_of_iso_unit (X := X) (Y := U) f e

/-- The canonical center twist satisfies this comparison with the pivotal
isomorphism on the original category. These data make sense without choosing
a dual in the center. -/
def CenterTwistInducedBy (p : PivotalStructure C) (t : BraidingTwist (Center C)) : Prop :=
  ∀ Z : Center C, (t.θ.hom.app Z).f ≫ centerDrinfeld Z = p.iso.hom.app Z.1

/-- The twist fixes the induction of the tensor unit for any right adjoint
of the forgetful functor, when the twist is induced by the given pivot. -/
theorem twist_induced_unit (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) {I : C ⥤ Center C} (a : Center.forget C ⊣ I) :
    t.θ.hom.app (I.obj (𝟙_ C)) = 𝟙 _ := by
  have hu : centerDrinfeld (𝟙_ (Center C)) = p.iso.hom.app (𝟙_ C) := by
    have h := ht (𝟙_ (Center C))
    rw [twist_tensorUnit, Center.id_f, Category.id_comp] at h
    exact h
  have fixes (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : (t.θ.hom.app Z).f ≫ f = f := by
    apply (cancel_mono (p.iso.hom.app (𝟙_ C))).mp
    calc
      _ = (t.θ.hom.app Z).f ≫ f ≫ centerDrinfeld (𝟙_ (Center C)) := by rw [hu, Category.assoc]
      _ = (t.θ.hom.app Z).f ≫ centerDrinfeld Z ≫ (doubleDual C).map f := by
        rw [centerDrinfeld_naturality_to_unit]
      _ = p.iso.hom.app Z.1 ≫ (doubleDual C).map f := by rw [← Category.assoc, ht]
      _ = _ := (p.iso.hom.naturality f).symm
  apply (a.homEquiv _ _).symm.injective
  change (t.θ.hom.app (I.obj (𝟙_ C))).f ≫ a.counit.app _ = (𝟙 _) ≫ a.counit.app _
  rw [Category.id_comp]
  exact fixes _ _

end CatLib.FusionCenter
