/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:58 +08:00
-/
module

public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.FusionCategory.Center.RelativeFusion
public import CatLib.TensorCategory.Pivotal.Cover.Preserving
public import CatLib.TensorCategory.PartialTrace

/-! # Pivotal structures on relative centers

When restriction from the ordinary center generates the relative center
under retracts, the ambient pivot lifts. This applies in particular to
every tensor subcategory of a fusion category in characteristic zero.

The spherical case addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory D] [MonoidalCategory C]
    [RigidCategory D] [RigidCategory C] {F : D ⥤ C} [F.Monoidal]
local notation "R" => RelativeCenter F
local notation "J" => restrict F

/-- Restriction and right duality give the same crossing, including the
inverse used to form the next mate. -/
theorem restrict_dual_crossing (Z : Center C) (U : D) :
    (((J).obj Z)ᘁ : R).2.β U = (Zᘁ : Center C).2.β (F.obj U) :=
  Iso.ext rfl

theorem restrict_double_crossing (Z : Center C) (U : D) :
    (((doubleDual R).obj ((J).obj Z)).2.β U).hom =
      (((doubleDual (Center C)).obj Z).2.β (F.obj U)).hom :=
  congrArg (RelativeHalfBraiding.mate (X := (Z.1ᘁ : C)) (Y := ((Z.1ᘁ : C)ᘁ : C)))
    (restrict_dual_crossing Z U)

/-- Restriction and right duality agree by the identity of the underlying object. -/
def restrictDual (Z : Center C) : ((J).obj Z)ᘁ ≅ (J).obj (Zᘁ : Center C) :=
  isoMk (Iso.refl _) fun U => by
    change 𝟙 _ ▷ F.obj U ≫ ((Zᘁ : Center C).2.β (F.obj U)).hom =
      ((((J).obj Z)ᘁ : R).2.β U).hom ≫ F.obj U ◁ 𝟙 _
    rw [restrict_dual_crossing, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]

/-- Pair a split inclusion with the transpose of the retraction. -/
theorem restrict_retract_eval {X : R} {Z : Center C} (r : Retract X ((J).obj Z)) :
    ∃ d : (Xᘁ : R) ⟶ (J).obj (Zᘁ : Center C),
      (d ⊗ₘ r.i) ≫ (J).map (ε_ Z (Zᘁ : Center C)) = ε_ X (Xᘁ : R) := by
  refine ⟨r.rᘁ ≫ (restrictDual Z).hom, ?_⟩
  rw [MonoidalCategory.tensorHom_def', Category.assoc, comp_whiskerRight, Category.assoc]
  have h : (restrictDual Z).hom ▷ (J).obj Z ≫ (J).map (ε_ Z (Zᘁ : Center C)) =
      ε_ ((J).obj Z) (((J).obj Z)ᘁ : R) := by
    apply Hom.ext
    change 𝟙 _ ▷ Z.1 ≫ ε_ Z.1 (Z.1ᘁ : C) = ε_ Z.1 (Z.1ᘁ : C)
    simp
  rw [h, rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, r.retract,
    whiskerLeft_id, Category.id_comp]

open Frobenius.PivotalTransport

/-- The forgetful functor identifies the chosen duals strictly. -/
theorem forget_dual_comparison (X : R) : dualComparison (forget F) X = Iso.refl _ := by
  symm
  apply rightDualIso_unique
  change η_ X.1 (X.1ᘁ) ≫ X.1 ◁ 𝟙 _ = 𝟙 _ ≫ η_ X.1 (X.1ᘁ) ≫ 𝟙 _
  simp

variable (gen : ∀ X : RelativeCenter F, ∃ Z : Center C, Nonempty (Retract X ((restrict F).obj Z)))
    (p : PivotalStructure C)
include gen

/-- Commutation with half-braidings is stable under retracts. -/
theorem pivotal_comm (X : R) (U : D) :
    p.iso.hom.app X.1 ▷ F.obj U ≫ (((doubleDual R).obj X).2.β U).hom =
      (X.2.β U).hom ≫ F.obj U ◁ p.iso.hom.app X.1 := by
  obtain ⟨Z,⟨r⟩⟩ := gen X
  let a : (J).obj Z ⟶ (doubleDual R).obj ((J).obj Z) := ⟨p.iso.hom.app Z.1, fun T => by
    rw [restrict_double_crossing]
    exact pivotal_center_comm p Z _⟩
  let b := r.i ≫ a ≫ (doubleDual R).map r.r
  have e : b.f = p.iso.hom.app X.1 := by
    change r.i.f ≫ p.iso.hom.app Z.1 ≫ (doubleDual C).map r.r.f = _
    have eq : r.i.f ≫ r.r.f = 𝟙 _ := congrArg Hom.f r.retract
    have h : r.r.f ≫ p.iso.hom.app X.1 = p.iso.hom.app Z.1 ≫ (doubleDual C).map r.r.f :=
      p.iso.hom.naturality r.r.f
    rw [← h,← Category.assoc,eq,Category.id_comp]
  rw [← e]
  exact b.comm U

omit gen
section
variable (comm : ∀ (X : RelativeCenter F) (U : D),
    p.iso.hom.app X.1 ▷ F.obj U ≫ (((doubleDual (RelativeCenter F)).obj X).2.β U).hom =
      (X.2.β U).hom ≫ F.obj U ◁ p.iso.hom.app X.1)

/-- The ambient component defines the pivotal isomorphism upstairs. -/
@[instance_reducible] def pivotalOfComm : PivotalStructure R where
  iso := NatIso.ofComponents (fun X => isoMk (p.iso.app X.1) (comm X))
    (fun f => Hom.ext (p.iso.hom.naturality f.f))
  tensor X Y := by
    apply Hom.ext
    rw [MonoidalCategory.tensorHom_def]
    have h := p.tensor X.1 Y.1
    rw [MonoidalCategory.tensorHom_def] at h
    exact h

/-- The lifted pivot makes the forgetful functor pivotal. -/
theorem pivotalOfComm_forget : PivotalPair.Preserves (forget F) (pivotalOfComm p comm) p := by
  intro X
  rw [doubleComparison, forget_dual_comparison, forget_dual_comparison]
  erw [show dualIso (Iso.refl (((forget F).obj X)ᘁ : C)) = Iso.refl _ from Iso.ext rightAdjointMate_id]
  change p.iso.hom.app X.1 ≫ 𝟙 _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

theorem pivotalOfComm_spherical (s : p.IsSpherical) : (pivotalOfComm p comm).IsSpherical := by
  intro X
  exact End.ext (Hom.ext (congrArg End.asHom (s X.1)))

/-- Restriction preserves the right partial trace on all morphisms. -/
theorem restrict_rightPartialTrace_of_comm {V W X : Center C} (a : V ⊗ X ⟶ W ⊗ X) :
    letI := centerPivotal p
    letI := pivotalOfComm p comm
    (J).map (FusionCategory.rightPartialTrace X a) =
      FusionCategory.rightPartialTrace ((J).obj X) ((J).map a) := by
  let := centerPivotal p
  let := pivotalOfComm p comm
  apply RelativeCenter.Hom.ext
  change (FusionCategory.rightPartialTrace X a).f = _
  simp only [FusionCategory.rightPartialTrace, FusionCategory.pivotalEvaluation, Center.comp_f,
    Center.whiskerLeft_f, Center.whiskerRight_f, Center.rightUnitor_inv_f, Center.associator_inv_f,
    Center.associator_hom_f, Center.rightUnitor_hom_f]
  rfl

end
include gen

/-- A pivotal lift obtained by restriction from central generators. -/
@[instance_reducible] def pivotal : PivotalStructure R :=
  pivotalOfComm p (pivotal_comm gen p)

theorem pivotal_forget : PivotalPair.Preserves (forget F) (pivotal gen p) p :=
  pivotalOfComm_forget p (pivotal_comm gen p)

theorem pivotal_spherical (s : p.IsSpherical) : (pivotal gen p).IsSpherical :=
  pivotalOfComm_spherical p (pivotal_comm gen p) s

theorem restrict_rightPartialTrace {V W X : Center C} (a : V ⊗ X ⟶ W ⊗ X) :
    letI := centerPivotal p
    letI := pivotal gen p
    (J).map (FusionCategory.rightPartialTrace X a) =
      FusionCategory.rightPartialTrace ((J).obj X) ((J).map a) :=
  restrict_rightPartialTrace_of_comm p (pivotal_comm gen p) a

end CatLib.RelativeCenter
