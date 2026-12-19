/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:26:26 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Crossings
public import CatLib.TensorCategory.RelativeModular.Adjoints
public import CatLib.TensorCategory.Center.RelativeRigid

/-! # The relative modular object in the centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category TensorFunctor RelativeHalfBraiding RelativeCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {I : D ⥤ C} (a : F ⊣ I) {G : C ⥤ D} (b : I ⊣ G)
  [RigidCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable (Z : Center C)

/-- Apply the two projection formulas on opposite sides of a central crossing. -/
def crossing (X : C) : G.obj Z.1 ⊗ F.obj X ≅ F.obj X ⊗ G.obj Z.1 :=
  right a b Z.1 X ≪≫ G.mapIso (Z.2.β X) ≪≫ (left a b X Z.1).symm

theorem crossing_natural {X Y : C} (f : X ⟶ Y) :
    G.obj Z.1 ◁ F.map f ≫ (crossing a b Z Y).hom =
      (crossing a b Z X).hom ≫ F.map f ▷ G.obj Z.1 := by
  apply (cancel_mono (left a b Y Z.1).hom).mp
  simp only [crossing,Iso.trans_hom,Iso.symm_hom,CategoryTheory.Functor.mapIso_hom,assoc,
    Iso.inv_hom_id,comp_id,left_natural,Iso.inv_hom_id_assoc,right_natural_assoc,
    ← G.map_comp_assoc,← G.map_comp,Z.2.naturality]

/-- Pulling the crossing through the first adjoint recovers the original
crossing after application of the second counit. -/
theorem crossing_counit (X : C) :
    (pull a (crossing a b Z X)).hom ≫ X ◁ b.counit.app Z.1 =
      b.counit.app Z.1 ▷ X ≫ (Z.2.β X).hom := by
  simp only [pull,Iso.trans_hom,Iso.symm_hom,CategoryTheory.Functor.mapIso_hom,assoc]
  rw [← double_left,← I.map_comp_assoc]
  simp only [crossing,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id,
    CategoryTheory.Functor.mapIso_hom,I.map_comp]
  erw [b.counit.naturality,double_right_assoc,Iso.hom_inv_id_assoc]
  rfl

theorem crossing_tensor (X Y : C) :
    crossing a b Z (X ⊗ Y) = joined (crossing a b Z X) (crossing a b Z Y) := by
  apply pull_ext a b
  rw [crossing_counit,pull_joined]
  have e : (Z.2.β (X ⊗ Y)).hom = (crossTests (Z.2.β X) (Z.2.β Y)).hom :=
    Z.2.monoidal X Y
  rw [e]
  exact crossTests_comm _ (crossing_counit a b Z X).symm (crossing_counit a b Z Y).symm

/-- The second right adjoint carries central objects to objects centralizing F. -/
def half : RelativeHalfBraiding F (G.obj Z.1) where
  β := crossing a b Z
  naturality := crossing_natural a b Z
  monoidal X Y := by
    rw [crossing_tensor]
    simpa only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,
      assoc] using! joined_hom (crossing a b Z X) (crossing a b Z Y)

variable {L : D ⥤ C} (l : L ⊣ F) [RigidCategory D]

/-- Shimizu, Proposition 4.7(3). A comparison of the two adjoints
supplies the relative modular object with a half-braiding over F. -/
def centralizer {X : D} (e : tensorRight X ⋙ L ≅ I) : RelativeHalfBraiding F X := by
  let u := atUnit (F := F) (Xᘁ)
  let : ExactPairing X ((F ⋙ tensorRight (Xᘁ)).obj (𝟙_ (Center C)).1) :=
    exactPairingCongrRight (X := X) u
  exact (half a (further l e) (𝟙_ (Center C))).leftDual X

include l a in
theorem IsRelative.centralizes {X : D} (h : IsRelative L I X) :
    Nonempty (RelativeHalfBraiding F X) := h.elim fun e => ⟨centralizer a l e⟩

end CatLib.RelativeModular
