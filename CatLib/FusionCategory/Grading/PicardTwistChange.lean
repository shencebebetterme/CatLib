/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:45:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorTwist

/-! # Transport of twisted charge actions

A change of sector representative only needs a fully faithful left module
functor to transport a twisted action. Both braidings enter via the
central lineators of the positive section.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (A : C ⥤ C) [A.Monoidal]
local notation "P" => Center.ofBraided C

/-- The comparison between ordinary and transformed charges on a left module. -/
structure TwistedCharge (M : Type*) [Category* M] [MonoidalLeftAction C M] where
  iso (X : C) (m : M) : X ⊙ₗ m ≅ A.obj X ⊙ₗ m
  naturality (X : C) {m n : M} (f : m ⟶ n) :
    X ⊴ₗ f ≫ (iso X n).hom = (iso X m).hom ≫ A.obj X ⊴ₗ f
  charge {X Y : C} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ m ≫ (iso Y m).hom = (iso X m).hom ≫ A.map f ⊵ₗ m
  action (X Y : C) (m : M) :
    (iso X (Y ⊙ₗ m)).hom = (centralActionIso ((P).obj X) Y m).hom ≫
      Y ⊴ₗ (iso X m).hom ≫ (centralActionIso ((P).obj Y) (A.obj X) m).hom
  tensor (X Y : C) (m : M) :
    (iso (X ⊗ Y) m).hom =
      (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (iso X m).hom ≫
        (centralActionIso ((P).obj Y) (A.obj X) m).hom ≫ A.obj X ⊴ₗ (iso Y m).hom ≫
        (αₗ (A.obj X) (A.obj Y) m).inv ≫ μ A X Y ⊵ₗ m

namespace TwistedCharge
attribute [reassoc] naturality charge
variable {A} (t : TwistedCharge A N) (J : M ⥤ N) [J.LeftLinear C] (ff : J.FullyFaithful)

/-- Conjugate by the two left action maps of a change of sectors. -/
def pullIso (X : C) (m : M) : X ⊙ₗ m ≅ A.obj X ⊙ₗ m :=
  ff.preimageIso ((μₗIso J X m).symm ≪≫ t.iso X (J.obj m) ≪≫ μₗIso J (A.obj X) m)

@[reassoc] theorem pullIso_map (X : C) (m : M) :
    μₗ J X m ≫ J.map (t.pullIso J ff X m).hom =
      (t.iso X (J.obj m)).hom ≫ μₗ J (A.obj X) m := by
  unfold pullIso
  rw [Functor.FullyFaithful.preimageIso_hom, ff.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_hom]
  exact (μₗIso J X m).hom_inv_id_assoc _

/-- Pull back the twist across a fully faithful left module functor. -/
def pull : TwistedCharge A M where
  iso := t.pullIso J ff
  naturality X m n f := by
    apply ff.map_injective
    apply (cancel_epi (μₗ J X m)).mp
    rw [Functor.map_comp, Functor.map_comp, ← μₗ_naturality_right_assoc, pullIso_map,
      t.naturality_assoc, pullIso_map_assoc, μₗ_naturality_right]
  charge {X Y} f m := by
    apply ff.map_injective
    apply (cancel_epi (μₗ J X m)).mp
    rw [Functor.map_comp, Functor.map_comp, ← μₗ_naturality_left_assoc, pullIso_map,
      t.charge_assoc, pullIso_map_assoc, μₗ_naturality_left]
  action X Y m := by
    apply ff.map_injective
    apply (cancel_epi (μₗ J X (Y ⊙ₗ m))).mp
    apply (cancel_epi (X ⊴ₗ μₗ J Y m)).mp
    rw [pullIso_map, t.naturality_assoc, t.action, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    erw [← centralActionIso_lineator_assoc ((P).obj X) Y J m, ← μₗ_naturality_right_assoc,
      ← actionHomRight_comp_assoc, pullIso_map, actionHomRight_comp_assoc,
      ← centralActionIso_lineator ((P).obj Y) (A.obj X) J m]
    rfl
  tensor X Y m := by
    apply ff.map_injective
    apply (cancel_epi (μₗ J (X ⊗ Y) m)).mp
    rw [pullIso_map, t.tensor]
    simp only [Functor.map_comp,Category.assoc]
    erw [← μₗ_naturality_left_assoc, μₗ_associativity_assoc, ← μₗ_naturality_right_assoc,
      ← actionHomRight_comp_assoc, pullIso_map, actionHomRight_comp_assoc,
      ← centralActionIso_lineator_assoc ((P).obj Y) (A.obj X) J m, ← μₗ_naturality_right_assoc,
      ← actionHomRight_comp_assoc, pullIso_map, actionHomRight_comp_assoc,
      μₗ_associativity_inv_assoc, μₗ_naturality_left]
    rfl

end TwistedCharge

namespace PicardModule
universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D : Type (max z u)} [Category.{u} D] [BraidedFusionCategory k D]
    (S : PicardModule k D) {B : D ⥤ D} [B.Monoidal]
local notation "R" => FusionCenter.reverseBraided (A := D)

/-- The action obtained from the negative section of central transport. -/
def twistedCharge (s : B ⋙ R ⋙ S.centralTransport ≅ R) [s.hom.IsMonoidal] :
    TwistedCharge B S.fusionBimodule.carrier where
  iso X m := (S.boundaryCrossing s X m).symm
  naturality X m n f := by
    dsimp only [Iso.symm_hom]
    apply (Iso.comp_inv_eq _).mpr
    rw [Category.assoc, S.boundaryCrossing_naturality, Iso.inv_hom_id_assoc]
    rfl
  charge {X Y} f m := by
    dsimp only [Iso.symm_hom]
    apply (Iso.comp_inv_eq _).mpr
    rw [Category.assoc, S.boundaryCrossing_charge, Iso.inv_hom_id_assoc]
    rfl
  action X Y m := by
    dsimp only [Iso.symm_hom]
    rw [twist_action.{u,z} S s]
    simp only [centralActionIso,Iso.trans_hom,Category.assoc]
    rfl
  tensor X Y m := by
    dsimp only [Iso.symm_hom]
    rw [twist_tensor.{u,z} S s]
    simp only [centralActionIso,Iso.trans_hom,Category.assoc]
    rfl

end PicardModule
end CatLib
