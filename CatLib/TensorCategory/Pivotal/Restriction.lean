/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:08 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Transport
public import CatLib.TensorCategory.QuantumTraceLaws

/-! # Restriction of pivotal structures

A fully faithful strong monoidal functor `F : C ⥤ D` pulls any pivot on `D`
back to `C`. The tensor constraint is checked by reflecting the two cap
equations of a morphism of paired objects. Neither semisimplicity nor a
choice of scalars on the unit is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Frobenius.PivotalTransport
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] {X Y : C}

namespace Frobenius.PivotalTransport

/-- A fully faithful monoidal functor reflects the condition that `f`
intertwines two given lifts to the double dual. -/
theorem reflect_natural [F.Full] [F.Faithful] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y)
    (h : F.map f ≫ (push F Q).liftIso.hom =
      (push F P).liftIso.hom ≫ (doubleDual D).map (F.map f)) :
    f ≫ Q.liftIso.hom = P.liftIso.hom ≫ (doubleDual C).map f := by
  obtain ⟨g, hg⟩ := (compatible_iff _ _ _).mpr h
  let u := F.preimage (X := Q.dual) (Y := P.dual) g
  have hu : F.map u = g := F.map_preimage _
  refine (compatible_iff _ _ _).mp ⟨u, ?_, ?_⟩
  · have e := hg.forward
    change g ▷ F.obj X ≫ μ F P.dual X ≫ F.map P.forward.evaluation' ≫ η F =
      F.obj Q.dual ◁ F.map f ≫ μ F Q.dual Y ≫ F.map Q.forward.evaluation' ≫ η F at e
    rw [← hu, μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc, cancel_epi, cancel_mono] at e
    exact F.map_injective e
  · have e := hg.backward
    change F.map f ▷ F.obj Q.dual ≫ μ F Y Q.dual ≫ F.map Q.backward.evaluation' ≫ η F =
      F.obj X ◁ g ≫ μ F X P.dual ≫ F.map P.backward.evaluation' ≫ η F at e
    rw [← hu, μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc, cancel_epi, cancel_mono] at e
    exact F.map_injective e

/-- Compare the chosen dual of `F.obj X` with the image of the chosen dual. -/
def dualComparison (X : C) : (F.obj X)ᘁ ≅ F.obj (Xᘁ : C) :=
  rightDualIso (RightRigidCategory.rightDual (F.obj X)).exact (mapExactPairing F X (Xᘁ : C))

/-- The canonical comparison `F(X**) ≅ F(X)**`. -/
def doubleComparison (X : C) : F.obj ((doubleDual C).obj X) ≅ (doubleDual D).obj (F.obj X) :=
  (dualComparison F (Xᘁ : C)).symm ≪≫ dualIso (dualComparison F X)

private theorem secondIso_push (x : X ≅ (doubleDual C).obj X) :
    (push F (Pairings.ofLift x)).secondIso =
      F.mapIso x ≪≫ (dualComparison F (Xᘁ : C)).symm := by
  symm
  apply rightDualIso_unique
  let V := (Xᘁ : C)
  let W := (Vᘁ : C)
  change (ε F ≫ F.map (η_ V W ≫ V ◁ x.inv) ≫ δ F V X) ≫
    F.obj V ◁ (F.map x.hom ≫ (dualComparison F V).inv) = _
  rw [whiskerLeft_comp, Category.assoc, Category.assoc, δ_natural_right_assoc,
    ← F.map_comp_assoc, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
    whiskerLeft_id, Category.comp_id]
  rw [← Category.assoc (F.map _), ← Category.assoc]
  exact rightDualIso_coevaluation (mapExactPairing F V W)
    (RightRigidCategory.rightDual (F.obj V)).exact

/-- The image of a lift is its image morphism followed by the canonical comparison. -/
theorem push_ofLift (x : X ≅ (doubleDual C).obj X) :
    (push F (Pairings.ofLift x)).liftIso.hom = F.map x.hom ≫ (doubleComparison F X).hom := by
  rw [Pairings.liftIso, secondIso_push, Iso.trans_hom, Iso.trans_hom, Category.assoc]
  rfl

end Frobenius.PivotalTransport

namespace PivotalStructure
variable [F.Full] [F.Faithful] (p : PivotalStructure D)

/-- The component of the restricted pivot, lifted using fullness and faithfulness. -/
def restrictIso (X : C) : X ≅ (doubleDual C).obj X :=
  F.preimageIso (p.iso.app (F.obj X) ≪≫ (doubleComparison F X).symm)

private theorem push_restrictIso (X : C) :
    (push F (Pairings.ofLift (p.restrictIso F X))).liftIso.hom = p.iso.hom.app (F.obj X) := by
  rw [push_ofLift, restrictIso, Functor.preimageIso_hom, F.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Restrict a pivot on `D` to the fully faithful tensor subcategory `F : C ⥤ D`. -/
def restrict : PivotalStructure C where
  iso := NatIso.ofComponents (p.restrictIso F) fun {X Y} f => by
    have e := reflect_natural F (Pairings.ofLift (p.restrictIso F X))
      (Pairings.ofLift (p.restrictIso F Y)) f (by
        rw [push_restrictIso, push_restrictIso]
        exact p.iso.hom.naturality (F.map f))
    rw [Pairings.liftIso_ofLift, Pairings.liftIso_ofLift] at e
    exact e
  tensor X Y := by
    let P := Pairings.ofLift (p.restrictIso F X)
    let Q := Pairings.ofLift (p.restrictIso F Y)
    have e := reflect_natural F (P.tensor Q) (Pairings.ofLift (p.restrictIso F (X ⊗ Y)))
      (𝟙 _) (by
        rw [F.map_id, Category.id_comp, (doubleDual D).map_id, Category.comp_id,
          push_restrictIso]
        apply (cancel_epi (μ F X Y)).mp
        rw [push_tensor, show (push F P).liftIso.hom = _ from p.push_restrictIso F X,
          show (push F Q).liftIso.hom = _ from p.push_restrictIso F Y,
          ← Category.assoc, ← p.tensor]
        exact p.iso.hom.naturality _)
    rw [Category.id_comp, (doubleDual C).map_id, Category.comp_id] at e
    simp only [P, Q,
      Pairings.liftIso_tensor, Pairings.liftIso_ofLift] at e
    exact e

/-- At each object, the restricted component maps to the given pivot after
identifying the two double duals. -/
theorem restrict_component (X : C) :
    F.map ((p.restrict F).iso.hom.app X) ≫ (doubleComparison F X).hom =
      p.iso.hom.app (F.obj X) :=
  (push_ofLift F (p.restrictIso F X)).symm.trans (p.push_restrictIso F X)

/-- The left trace can be calculated in any pair of pairings presenting the pivot. -/
theorem leftTrace_pairings {q : PivotalStructure C} (P : Pairings X)
    (h : q.iso.app X = P.liftIso) (f : X ⟶ X) :
    q.leftTrace f = P.forward.coevaluation' ≫ f ▷ P.dual ≫ P.backward.evaluation' := by
  change (leftQuantumTrace (f ≫ (q.iso.app X).hom)).asHom = _
  rw [h]
  exact leftQuantumTrace_of_pairings P.forward P.backward f

/-- The right trace closes the same paired object with the roles of the
two pairings interchanged. -/
theorem rightTrace_pairings {q : PivotalStructure C} (P : Pairings X)
    (h : q.iso.app X = P.liftIso) (f : X ⟶ X) :
    q.rightTrace f = P.backward.coevaluation' ≫ P.dual ◁ f ≫ P.forward.evaluation' := by
  have cup := rightDualIso_coevaluation (RightRigidCategory.rightDual P.dual).exact P.backward
  have cap := rightDualIso_evaluation P.forward (RightRigidCategory.rightDual X).exact
  change η_ P.dual (P.dualᘁ) ≫ P.dual ◁ P.secondIso.inv = _ at cup
  change P.firstIso.inv ▷ X ≫ ε_ X (Xᘁ) = _ at cap
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (q.iso.app X).inv) ≫ _ ≫ _ = _
  rw [h]
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (P.firstIso.invᘁ ≫ P.secondIso.inv)) ≫ _ ≫ _ = _
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange_assoc P.firstIso.inv P.secondIso.inv, ← whisker_exchange_assoc P.firstIso.inv f,
    cap, ← Category.assoc, cup]

/-- Left traces in the image are obtained by conjugation by the unit comparison. -/
theorem restrict_leftTrace (f : X ⟶ X) :
    p.leftTrace (F.map f) = ε F ≫ F.map ((p.restrict F).leftTrace f) ≫ η F := by
  let P := Pairings.ofLift (p.restrictIso F X)
  rw [leftTrace_pairings (push F P) (Iso.ext (p.push_restrictIso F X).symm),
    leftTrace_pairings P (q := p.restrict F) (Pairings.liftIso_ofLift (p.restrictIso F X)).symm]
  change (ε F ≫ F.map P.forward.coevaluation' ≫ δ F X P.dual) ≫
    F.map f ▷ F.obj P.dual ≫ μ F X P.dual ≫ F.map P.backward.evaluation' ≫ η F = _
  simp only [Category.assoc, δ_natural_left_assoc, δ_μ_assoc, F.map_comp]

/-- The same conjugation formula holds for right traces. -/
theorem restrict_rightTrace (f : X ⟶ X) :
    p.rightTrace (F.map f) = ε F ≫ F.map ((p.restrict F).rightTrace f) ≫ η F := by
  let P := Pairings.ofLift (p.restrictIso F X)
  rw [rightTrace_pairings (push F P) (Iso.ext (p.push_restrictIso F X).symm),
    rightTrace_pairings P (q := p.restrict F) (Pairings.liftIso_ofLift (p.restrictIso F X)).symm]
  change (ε F ≫ F.map P.backward.coevaluation' ≫ δ F P.dual X) ≫
    F.obj P.dual ◁ F.map f ≫ μ F P.dual X ≫ F.map P.forward.evaluation' ≫ η F = _
  simp only [Category.assoc, δ_natural_right_assoc, δ_μ_assoc, F.map_comp]

variable {p}

/-- Equality of the two traces on all endomorphisms descends along `F`. -/
theorem IsTraceSpherical.restrict (h : p.IsTraceSpherical) :
    (p.restrict F).IsTraceSpherical := by
  intro X f
  have e := h (F.map f)
  rw [p.restrict_leftTrace F, p.restrict_rightTrace F, cancel_epi, cancel_mono] at e
  exact F.map_injective e

/-- Equality of dimensions on dual objects descends even when trace
sphericity is not assumed. -/
theorem IsSpherical.restrict (h : p.IsSpherical) : (p.restrict F).IsSpherical := by
  intro X
  have e := congrArg End.asHom ((h (F.obj X)).trans (pivotalDimension_iso p (dualComparison F X)))
  rw [← leftTrace_id, ← leftTrace_id, ← F.map_id, ← F.map_id,
    p.restrict_leftTrace F, p.restrict_leftTrace F, cancel_epi, cancel_mono] at e
  exact End.ext (by simpa only [leftTrace_id] using F.map_injective e)

end PivotalStructure
end CatLib
