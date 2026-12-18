/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:17:38 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Basic

/-! # The universal property of the pivotal cover -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

/-- A monoidal functor preserves pivots when its double-dual comparison
identifies the two pivotal isomorphisms. -/
def Preserves (F : C ⥤ D) [F.Monoidal] (p : PivotalStructure C) (q : PivotalStructure D) :=
  ∀ X, F.map (p.iso.hom.app X) ≫ (doubleComparison F X).hom = q.iso.hom.app (F.obj X)

variable (F : C ⥤ D) [F.Monoidal]

/-- Data of a strong monoidal functor into the cover strictly over F.
Only the object lifts are choices. All arrows and structural isomorphisms
are fixed downstairs, and each has at most one lift. -/
@[ext] structure Over where
  component (X : C) : F.obj X ≅ (doubleDual D).obj (F.obj X)
  natural {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (component Y).hom = (component X).hom ≫ (doubleDual D).map (F.map f)
  unit : ε F ≫ (component (𝟙_ C)).hom =
    (doubleDualUnit (C := D)).hom ≫ (doubleDual D).map (ε F)
  tensor (X Y : C) : μ F X Y ≫ (component (X ⊗ Y)).hom =
    (((component X ⊗ᵢ component Y) ≪≫ doubleDualTensor _ _).hom) ≫
      (doubleDual D).map (μ F X Y)

namespace Over
variable {F} (t : Over F)

def functor : C ⥤ PivotalPair D where
  obj X := ⟨F.obj X, t.component X⟩
  map f := ⟨F.map f, t.natural f⟩
  map_id X := Subtype.ext (F.map_id X)
  map_comp f g := Subtype.ext (F.map_comp f g)

instance : t.functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := isoMk (εIso F) t.unit
  μIso := fun X Y => isoMk (μIso F X Y) (t.tensor X Y)
  μIso_hom_natural_left := fun f Y => Subtype.ext (μ_natural_left F f Y)
  μIso_hom_natural_right := fun X f => Subtype.ext (μ_natural_right F X f)
  associativity := fun X Y Z => Subtype.ext (Functor.LaxMonoidal.associativity F X Y Z)
  left_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.left_unitality F X)
  right_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.right_unitality F X) }

omit [RightRigidCategory C] in
theorem forget_eq : t.functor ⋙ forget D = F := rfl

theorem preserves_iff (p : PivotalStructure C) :
    Preserves t.functor p (pivotal D) ↔
      ∀ X, F.map (p.iso.hom.app X) ≫ (doubleComparison F X).hom = (t.component X).hom :=
  ⟨fun h X => congrArg Subtype.val (h X), fun h X => Subtype.ext (h X)⟩

end Over

variable (p : PivotalStructure C)

/-- The lift has the original tensorator and the image pivot. -/
def liftOver : Over F where
  component X := (image F ⟨X, p.iso.app X⟩).lift
  natural {X Y} f := image_natural F (X := ⟨X, p.iso.app X⟩) (Y := ⟨Y, p.iso.app Y⟩)
    ⟨f, p.iso.hom.naturality f⟩
  unit := by
    rw [show p.iso.app (𝟙_ C) = doubleDualUnit from Iso.ext (pivotal_unit_component p)]
    exact image_unit F
  tensor X Y := by
    rw [show p.iso.app (X ⊗ Y) =
      (p.iso.app X ⊗ᵢ p.iso.app Y) ≪≫ doubleDualTensor X Y from Iso.ext (p.tensor X Y)]
    exact image_tensor F ⟨X, p.iso.app X⟩ ⟨Y, p.iso.app Y⟩

/-- Shimizu, Theorem 4.3, with uniqueness of the lift over the fixed
monoidal functor, including all structural maps. -/
theorem universal : ∃! t : Over F, Preserves t.functor p (pivotal D) := by
  refine ⟨liftOver F p, ((liftOver F p).preserves_iff p).mpr (fun _ => rfl), ?_⟩
  intro t h
  exact Over.ext (funext fun X => Iso.ext (((t.preserves_iff p).mp h X).symm))


end CatLib.FusionCenter.PivotalPair
