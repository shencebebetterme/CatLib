/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:33:10 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.FreeAdjunction
public import CatLib.CategoryTheory.Linear.ModuleObjects.Underlying

/-! # Matrix entries at the free module
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

namespace DualFamily
variable (p : DualFamily k K) [HasFiniteBiproducts C] [HasCokernels C] {X Y Z : C}
variable {F : C ⥤ D} [F.Additive] [F.Linear k] (s : End (underlying k K F))

omit [HasFiniteBiproducts C] [HasCokernels C] in
@[reassoc] theorem raw_natural {M N : ModuleObjects k K C} (f : M ⟶ N) :
    F.map (hom f) ≫ s.asHom.app N = s.asHom.app M ≫ F.map (hom f) := s.asHom.naturality f

/-- Evaluate at the free object, and enter via the unit. -/
def columnAt (X : C) : F.obj X ⟶ F.obj (p.obj X) :=
  F.map (p.ι X 1) ≫ s.asHom.app (p.freeObj X)

@[reassoc] theorem columnAt_natural (f : X ⟶ Y) :
    F.map f ≫ p.columnAt s Y = p.columnAt s X ≫ F.map (p.map f) := by
  have h := s.asHom.naturality ((p.free C).map f)
  change F.map (p.map f) ≫ s.asHom.app (p.freeObj Y) =
    s.asHom.app (p.freeObj X) ≫ F.map (p.map f) at h
  rw [columnAt, columnAt, assoc, ← h, ← F.map_comp_assoc, ← p.ι_map, F.map_comp, assoc]

/-- Projection to any linear functional on the coefficient algebra. -/
def entry (l : K →ₗ[k] k) : End F := .of {
  app X := p.columnAt s X ≫ F.map (p.π X l)
  naturality X Y f := by
    rw [columnAt_natural_assoc, ← F.map_comp, p.map_π, F.map_comp, assoc] }

theorem entry_app (l : K →ₗ[k] k) (X : C) :
    (p.entry s l).asHom.app X = p.columnAt s X ≫ F.map (p.π X l) := rfl

/-- A transformation is determined by the column at the unit. -/
@[reassoc] theorem columnAt_induce (M : ModuleObjects k K C) (f : X ⟶ M.obj) :
    p.columnAt s X ≫ F.map (hom (p.induce (M := M) f)) = F.map f ≫ s.asHom.app M := by
  rw [columnAt, assoc, ← raw_natural, ← F.map_comp_assoc, p.ι_one_induce]

theorem entry_ext {s t : End (underlying k K F)}
    (h : ∀ i, p.entry s (p.coord i) = p.entry t (p.coord i)) : s = t := by
  have e (X : C) : p.columnAt s X = p.columnAt t X := by
    rw [← comp_id (p.columnAt s X), ← comp_id (p.columnAt t X), ← p.image_resolution F X,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← assoc, ← assoc, ← p.entry_app, ← p.entry_app, h]
  apply End.ext
  apply NatTrans.ext
  funext M
  have b := p.columnAt_induce s M (𝟙 M.obj)
  rw [e, columnAt_induce, F.map_id, id_comp, id_comp] at b
  exact b.symm

end DualFamily

end CatLib.ModuleObjects
