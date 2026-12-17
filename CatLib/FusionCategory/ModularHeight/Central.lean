/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:06:56 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Descent
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.FusionCategory.Center.Balancing

/-! # Pivots on a category presented by a central functor

A twist descends to a pivot precisely when it fixes the maps to the
unit. Morphisms between underlying objects need not lie in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalDescent
open CategoryTheory MonoidalCategory FusionCenter Functor.LaxMonoidal
attribute [local instance] centerRigid
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [RigidCategory D]
    (F : C ⥤ Center D) [F.Braided] (t : BraidingTwist C)

/-- The bidual comparison on the image of a braided functor into a center. -/
def comparison (X : C) : (F.obj X).1 ≅ (doubleDual D).obj (F.obj X).1 :=
  (Center.forget D).mapIso (F.mapIso (t.θ.app X) ≪≫ drinfeldIso (F.obj X))

omit [F.Braided] in
theorem comparison_hom (X : C) :
    (comparison F t X).hom = (F.map (t.θ.hom.app X)).f ≫ centerDrinfeld (F.obj X) := by
  rw [← centerDrinfeldIso_underlying]
  rfl

private theorem comparison_tensor_center (X Y : C) :
    μ F X Y ≫ F.map (t.θ.hom.app (X ⊗ Y)) ≫ (drinfeldIso (F.obj (X ⊗ Y))).hom =
      ((F.map (t.θ.hom.app X) ≫ (drinfeldIso (F.obj X)).hom) ⊗ₘ
       (F.map (t.θ.hom.app Y) ≫ (drinfeldIso (F.obj Y)).hom)) ≫
      (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫ (doubleDual (Center D)).map (μ F X Y) := by
  let a (X : C) : F.obj X ⟶ F.obj X := F.map (t.θ.hom.app X)
  have hc : (doubleBraiding (F.obj X) (F.obj Y)).hom ≫ (a X ⊗ₘ a Y) =
      (a X ⊗ₘ a Y) ≫ (doubleBraiding (F.obj X) (F.obj Y)).hom := by
    simp [doubleBraiding, BraidedCategory.braiding_naturality]
  rw [t.tensor, F.map_comp, Category.assoc (F.map _), μ_map_doubleBraiding_assoc, ← μ_natural_assoc]
  change (doubleBraiding (F.obj X) (F.obj Y)).hom ≫ (a X ⊗ₘ a Y) ≫ μ F X Y ≫
    (drinfeldIso (F.obj (X ⊗ Y))).hom = _
  erw [drinfeldIso_natural (μ F X Y), ← Category.assoc, hc, Category.assoc,
    ← Category.assoc (doubleBraiding _ _).hom, drinfeldIso_tensor, Category.assoc,
    ← Category.assoc, tensorHom_comp_tensorHom]

theorem comparison_tensor (X Y : C) :
    μ (F ⋙ Center.forget D) X Y ≫ (comparison F t (X ⊗ Y)).hom =
      ((comparison F t X).hom ⊗ₘ (comparison F t Y).hom) ≫
      (doubleDualTensor (F.obj X).1 (F.obj Y).1).hom ≫
      (doubleDual D).map (μ (F ⋙ Center.forget D) X Y) := by
  have h := congrArg Center.Hom.f (comparison_tensor_center F t X Y)
  simp only [Center.comp_f, Center.tensor_f, centerDoubleDualTensor_hom, centerDoubleDual_map] at h
  have e : μ (F ⋙ Center.forget D) X Y = (μ F X Y).f := Category.id_comp _
  rw [e]
  exact h

/-- The given twist is induced by the pivot after forgetting the central structure. -/
def Induces (p : PivotalStructure D) : Prop :=
  ∀ X : C, (F.map (t.θ.hom.app X)).f ≫ centerDrinfeld (F.obj X) = p.iso.hom.app (F.obj X).1

/-- The twist fixes every map to the tensor unit. -/
def FixesUnit : Prop :=
  ∀ X : C, ∀ f : (F.obj X).1 ⟶ 𝟙_ D, (F.map (t.θ.hom.app X)).f ≫ f = f

omit [F.Braided] in
theorem fixesUnit_of_induces (p : PivotalStructure D) (hp : Induces F t p) : FixesUnit F t := by
  have hu : centerDrinfeld (𝟙_ (Center D)) = p.iso.hom.app (𝟙_ D) := by
    have h := centerBraidingTwist_induced p (𝟙_ (Center D))
    rw [twist_tensorUnit, Center.id_f, Category.id_comp] at h
    exact h
  intro X f
  apply (cancel_mono (p.iso.hom.app (𝟙_ D))).mp
  calc
    _ = (F.map (t.θ.hom.app X)).f ≫ f ≫ centerDrinfeld (𝟙_ (Center D)) := by rw [hu, Category.assoc]
    _ = _ := by
      rw [← centerDrinfeld_naturality_to_unit, ← Category.assoc, hp X, ← p.iso.hom.naturality]
      rfl

/-- The cap test for descending any balancing, with no ribbon assumption. -/
theorem exists_induced_iff [RightRigidCategory C]
    (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X).1)) :
    (∃ p : PivotalStructure D, Induces F t p) ↔ FixesUnit F t := by
  refine ⟨fun ⟨p, hp⟩ => fixesUnit_of_induces F t p hp, fun h => ?_⟩
  let u : 𝟙_ D ≅ (doubleDual D).obj (𝟙_ D) :=
    (Center.forget D).mapIso (drinfeldIso (𝟙_ (Center D)))
  have cap (X : C) (f : (F.obj X).1 ⟶ 𝟙_ D) :
      f ≫ u.hom = (comparison F t X).hom ≫ (doubleDual D).map f := by
    rw [comparison_hom, Category.assoc, centerDrinfeld_naturality_to_unit,
      ← Category.assoc, h X f, ← centerDrinfeldIso_underlying]
    rfl
  obtain ⟨q, hq⟩ := exists_pivot (F ⋙ Center.forget D) (comparison F t)
    (comparison_tensor F t) u cap dom
  refine ⟨q, fun X => ?_⟩
  exact (comparison_hom F t X).symm.trans (hq X).symm

theorem induces_pullback [F.Full] [F.Faithful] (p : PivotalStructure D) :
    Induces F ((centerBraidingTwist p).pullback F) p := by
  intro X
  rw [BraidingTwist.map_pullback]
  exact centerBraidingTwist_induced p _

end CatLib.PivotalDescent
