/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:31:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Resolution
public import CatLib.CategoryTheory.Linear.ModuleObjects.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Free objects for finite projective coefficient algebras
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

/-- Multiplication in the coefficient algebra on the first factor. -/
def left (X : C) (a : K) : p.obj X ⟶ p.obj X :=
  p.desc ((p.ι X).comp (Algebra.lmul k K a))

@[reassoc] theorem ι_left (X : C) (b a : K) :
    p.ι X b ≫ p.left X a = p.ι X (a*b) := p.ι_desc _ _

def representation (X : C) : K →ₐ[k] End (p.obj X) where
  toFun a := .of (p.left X a)
  map_zero' := by
    apply End.ext
    apply p.hom_ext
    intro b
    change _ ≫ p.left X 0 = _ ≫ 0
    rw [ι_left, zero_mul, map_zero, comp_zero]
  map_one' := by
    apply End.ext
    apply p.hom_ext
    intro b
    change _ ≫ p.left X 1 = _ ≫ 𝟙 _
    rw [ι_left, one_mul, comp_id]
  map_mul' a c := by
    apply End.ext
    apply p.hom_ext
    intro b
    change _ ≫ p.left X _ = _ ≫ p.left X c ≫ p.left X a
    rw [ι_left, ι_left_assoc, ι_left, mul_assoc]
  map_add' a c := by
    apply End.ext
    apply p.hom_ext
    intro b
    change _ ≫ p.left X _ = _ ≫ (p.left X a + p.left X c)
    rw [Preadditive.comp_add, ι_left, ι_left, ι_left, add_mul, map_add]
  commutes' r := by
    apply End.ext
    apply p.hom_ext
    intro b
    change _ ≫ p.left X _ = _ ≫ (r • 𝟙 _)
    rw [ι_left, ← Algebra.smul_def, map_smul, Linear.comp_smul, comp_id]

/-- The regular action on the copower. -/
def freeObj (X : C) : ModuleObjects k K C := ⟨p.obj X, p.representation X⟩

@[reassoc] theorem free_comm (f : X ⟶ Y) (a : K) :
    p.left X a ≫ p.map f = p.map f ≫ p.left Y a := by
  apply p.hom_ext
  intro v
  rw [ι_left_assoc, ι_map, ι_map_assoc, ι_left]

variable (C) in
def free : C ⥤ ModuleObjects k K C where
  obj := p.freeObj
  map f := ⟨p.map f, p.free_comm f⟩
  map_id X := ext (p.hom_ext fun v => (p.ι_map (𝟙 X) v).trans
    ((id_comp _).trans (comp_id _).symm))
  map_comp f g := ext (p.hom_ext fun v => by
    change _ ≫ p.map (f ≫ g) = _ ≫ p.map f ≫ p.map g
    rw [ι_map, ι_map_assoc, ι_map, assoc])

end DualFamily

end CatLib.ModuleObjects
