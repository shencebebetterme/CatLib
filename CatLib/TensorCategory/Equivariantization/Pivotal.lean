/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:24:42 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Rigid
public import CatLib.TensorCategory.Pivotal.Cover.Preserving
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Equivariantization of a pivotal category

For an action preserving a pivot, the pivotal maps intertwine the
equivariance on each object with the canonical action on its bidual.
Both traces of an equivariant endomorphism are calculated on the carrier.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction FusionCenter Frobenius.PivotalTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]

/-- The equivariance on the right dual is the inverse mate, with the
comparison between the chosen duals inserted. -/
theorem dual_action (X : EquivariantObject G C) (g : G) :
    ((Xᘁ : EquivariantObject G C).u g).hom =
      (dualComparison (act C g) X.obj).inv ≫ rightAdjointMate (X.u g).inv := by
  let F := act C g
  let a := mapExactPairing F X.obj (X.objᘁ : C)
  let b := (RightRigidCategory.rightDual (F.obj X.obj)).exact
  let i := X.u g
  apply pairing_right_ext a i
  refine (exists_pairing_right a (RightRigidCategory.rightDual X.obj).exact i).choose_spec.1.trans ?_
  change η_ X.obj (X.objᘁ) = a.coevaluation' ≫
    (i.hom ⊗ₘ ((rightDualIso a b).hom ≫ rightAdjointMate i.inv))
  rw [tensorHom_def', whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
    rightDualIso_coevaluation]
  change _ = (η_ (F.obj X.obj) _ ≫ F.obj X.obj ◁ rightAdjointMate i.inv) ≫ i.hom ▷ _
  rw [coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

theorem dual_action_inv (X : EquivariantObject G C) (g : G) :
    ((Xᘁ : EquivariantObject G C).u g).inv =
      rightAdjointMate (X.u g).hom ≫ (dualComparison (act C g) X.obj).hom := by
  apply (cancel_epi ((Xᘁ : EquivariantObject G C).u g).hom).mp
  rw [Iso.hom_inv_id, dual_action, Category.assoc, ← Category.assoc (rightAdjointMate _),
    ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id]

/-- The action on the bidual is exactly the double-dual comparison followed
by the double dual of the action. -/
theorem bidual_action (X : EquivariantObject G C) (g : G) :
    (((doubleDual _).obj X).u g).hom =
      (doubleComparison (act C g) X.obj).hom ≫ (doubleDual C).map (X.u g).hom := by
  change ((((Xᘁ : EquivariantObject G C)ᘁ : EquivariantObject G C)).u g).hom = _
  rw [dual_action, dual_action_inv, comp_rightAdjointMate, doubleComparison, Iso.trans_hom,
    Category.assoc]
  rfl

local notation "E" => EquivariantObject G C
local notation "U" => forget G C

omit [RightRigidCategory C] in
private theorem whiskerLeft_carrier (X : E) {Y Z : E} (f : Y ⟶ Z) :
    (X ◁ f).hom = X.obj ◁ f.hom := id_tensorHom _ _

omit [RightRigidCategory C] in
private theorem whiskerRight_carrier {X Y : E} (f : X ⟶ Y) (Z : E) :
    (f ▷ Z).hom = f.hom ▷ Z.obj := tensorHom_id _ _

theorem mate_carrier {X Y : E} (f : X ⟶ Y) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  simp only [rightAdjointMate, comp_hom, whiskerLeft_carrier, whiskerRight_carrier]
  rfl

theorem forget_dualComparison (X : E) : dualComparison (U) X = Iso.refl _ := by
  symm
  apply rightDualIso_unique
  change η_ X.obj (X.objᘁ) ≫ X.obj ◁ 𝟙 _ = 𝟙 _ ≫ η_ X.obj (X.objᘁ) ≫ 𝟙 _
  simp

theorem forget_doubleComparison (X : E) : doubleComparison (U) X = Iso.refl _ := by
  apply Iso.ext
  change (dualComparison (U) (Xᘁ : E)).inv ≫ rightAdjointMate (dualComparison (U) X).hom = 𝟙 _
  rw [forget_dualComparison, forget_dualComparison, Iso.refl_inv, Iso.refl_hom,
    rightAdjointMate_id]
  exact Category.id_comp (𝟙 ((X.objᘁ : C)ᘁ : C))

variable (p : PivotalStructure C)
    (hp : ∀ g : G, PivotalPair.Preserves (act C g) p p)

/-- A component of the pivot as an equivariant isomorphism. -/
def pivotIso (X : E) : X ≅ (doubleDual E).obj X :=
  isoMk (p.iso.app X.obj) (fun g => by
    rw [bidual_action, ← Category.assoc]
    change (X.u g).hom ≫ p.iso.hom.app X.obj =
      ((act C g).map (p.iso.hom.app X.obj) ≫ (doubleComparison (act C g) X.obj).hom) ≫ _
    rw [hp g X.obj]
    exact p.iso.hom.naturality (X.u g).hom)

theorem pivotIso_forget (X : E) :
    (U).map (pivotIso p hp X).hom ≫ (doubleComparison (U) X).hom = p.iso.hom.app ((U).obj X) := by
  rw [forget_doubleComparison, Iso.refl_hom, Category.comp_id]
  rfl

/-- Lift the original pivot to equivariant objects. -/
def equivariantPivot : PivotalStructure E where
  iso := NatIso.ofComponents (pivotIso p hp) (fun {X Y} f => by
    apply Hom.ext
    change f.hom ≫ p.iso.hom.app Y.obj = p.iso.hom.app X.obj ≫
      (rightAdjointMate (rightAdjointMate f)).hom
    rw [mate_carrier, mate_carrier]
    exact p.iso.hom.naturality f.hom)
  tensor := PivotalPair.tensor_of_faithful (U) (pivotIso p hp) p (pivotIso_forget p hp)

theorem equivariantPivot_preserves : PivotalPair.Preserves (U) (equivariantPivot p hp) p :=
  pivotIso_forget p hp

@[simp] theorem equivariantPivot_leftTrace {X : E} (f : X ⟶ X) :
    ((equivariantPivot p hp).leftTrace f).hom = p.leftTrace f.hom := by
  have h := (equivariantPivot_preserves p hp).leftTrace f
  change p.leftTrace f.hom = 𝟙 _ ≫ ((equivariantPivot p hp).leftTrace f).hom ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm

@[simp] theorem equivariantPivot_rightTrace {X : E} (f : X ⟶ X) :
    ((equivariantPivot p hp).rightTrace f).hom = p.rightTrace f.hom := by
  have h := (equivariantPivot_preserves p hp).rightTrace f
  change p.rightTrace f.hom = 𝟙 _ ≫ ((equivariantPivot p hp).rightTrace f).hom ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm

theorem equivariantPivot_spherical (hs : p.IsTraceSpherical) :
    (equivariantPivot p hp).IsTraceSpherical := by
  intro X f
  apply Hom.ext
  rw [equivariantPivot_leftTrace, equivariantPivot_rightTrace, hs]

end CatLib.EquivariantObject
