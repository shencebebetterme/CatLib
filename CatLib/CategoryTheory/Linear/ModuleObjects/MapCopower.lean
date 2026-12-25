/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:01:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Resolution

/-! # Copowers by finite projectives commute with all linear functors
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
variable {V : Type*} [AddCommGroup V] [Module k V]
  (p : DualFamily k V) [HasFiniteBiproducts C] [HasCokernels C]
  (F : C ⥤ D) [F.Additive] [F.Linear k]

variable {X : C} {Y : D}

/-- Extend a linear family after applying F. -/
def mapDesc (f : V →ₗ[k] (F.obj X ⟶ Y)) : F.obj (p.obj X) ⟶ Y :=
  ∑ i, F.map (p.π X (p.coord i)) ≫ f (p.vector i)

omit [F.Additive] in
@[reassoc] theorem map_ι_desc (f : V →ₗ[k] (F.obj X ⟶ Y)) (v : V) :
    F.map (p.ι X v) ≫ p.mapDesc F f = f v := by
  simp only [mapDesc, Preadditive.comp_sum, ← F.map_comp_assoc, ι_π, F.map_smul,
    F.map_id, Linear.smul_comp, id_comp]
  exact p.sum f v

variable [HasFiniteBiproducts D] [HasCokernels D]

/-- The comparison is invertible without any exactness hypothesis. -/
def mapIso (X : C) : p.obj (F.obj X) ≅ F.obj (p.obj X) where
  hom := p.desc ((F.mapLinearMap k).comp (p.ι X))
  inv := p.mapDesc F (p.ι (F.obj X))
  hom_inv_id := p.hom_ext fun v => by
    rw [ι_desc_assoc, comp_id]
    exact p.map_ι_desc F _ _
  inv_hom_id := p.map_ext F fun v => by
    rw [map_ι_desc_assoc, ι_desc, comp_id]
    rfl

@[reassoc] theorem ι_mapIso (X : C) (v : V) :
    p.ι (F.obj X) v ≫ (p.mapIso F X).hom = F.map (p.ι X v) :=
  p.ι_desc ((F.mapLinearMap k).comp (p.ι X)) v

@[reassoc] theorem ι_mapIso_inv (X : C) (v : V) :
    F.map (p.ι X v) ≫ (p.mapIso F X).inv = p.ι (F.obj X) v :=
  p.map_ι_desc F (p.ι (F.obj X)) v

end DualFamily

end CatLib.ModuleObjects
