/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:31:14 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Presentation

/-! # Projections of a finite projective copower and additive functors
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C]

namespace DualFamily
variable (p : DualFamily k V) [HasFiniteBiproducts C] [HasCokernels C] {X Y Z : C}

def map (f : X ⟶ Y) : p.obj X ⟶ p.obj Y := p.desc ((Linear.leftComp k _ f).comp (p.ι Y))

@[reassoc] theorem ι_map (f : X ⟶ Y) (v : V) :
    p.ι X v ≫ p.map f = f ≫ p.ι Y v := p.ι_desc _ v

def π (X : C) (l : V →ₗ[k] k) : p.obj X ⟶ X := p.desc (l.smulRight (𝟙 X))

@[reassoc] theorem ι_π (v : V) (X : C) (l : V →ₗ[k] k) :
    p.ι X v ≫ p.π X l = l v • 𝟙 X := p.ι_desc _ v

@[reassoc] theorem map_π (f : X ⟶ Y) (l : V →ₗ[k] k) :
    p.map f ≫ p.π Y l = p.π X l ≫ f := by
  apply p.hom_ext
  intro v
  rw [p.ι_map_assoc, p.ι_π, p.ι_π_assoc, Linear.comp_smul, Linear.smul_comp, id_comp, comp_id]

theorem resolution (X : C) :
    ∑ i, p.π X (p.coord i) ≫ p.ι X (p.vector i) = 𝟙 (p.obj X) := by
  apply p.hom_ext
  intro v
  rw [Preadditive.comp_sum, comp_id]
  simp only [ι_π_assoc, Linear.smul_comp, id_comp]
  exact p.sum (p.ι X) v

variable (F : C ⥤ D) [F.Additive]

theorem image_resolution (X : C) :
    ∑ i, F.map (p.π X (p.coord i)) ≫ F.map (p.ι X (p.vector i)) = 𝟙 (F.obj (p.obj X)) := by
  simp_rw [← F.map_comp, ← F.map_sum, p.resolution, F.map_id]

theorem map_ext {Y : D} {f g : F.obj (p.obj X) ⟶ Y}
    (h : ∀ v, F.map (p.ι X v) ≫ f = F.map (p.ι X v) ≫ g) : f = g := by
  rw [← id_comp f, ← id_comp g, ← p.image_resolution F X, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [assoc, h]

end DualFamily

end CatLib.ModuleObjects
