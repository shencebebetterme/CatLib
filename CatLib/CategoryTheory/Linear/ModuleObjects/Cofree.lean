/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:46:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Evaluation
public import CatLib.CategoryTheory.Linear.ModuleObjects.FreeAdjunction

/-! # Coinduction on the dual of the regular module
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

def shift (X : C) (a : K) : p.dual.obj X ⟶ p.dual.obj X :=
  p.collect ((p.ev X).comp ((Algebra.lmul k K).toLinearMap.flip a))

@[reassoc] theorem shift_ev (X : C) (b a : K) :
    p.shift X b ≫ p.ev X a = p.ev X (a*b) := p.collect_ev _ _

/-- Translation of linear forms by right multiplication. -/
def corepresentation (X : C) : K →ₐ[k] End (p.dual.obj X) where
  toFun a := .of (p.shift X a)
  map_one' := by
    apply End.ext
    apply p.ev_ext
    intro a
    change p.shift _ 1 ≫ _ = 𝟙 _ ≫ _
    rw [shift_ev, mul_one, id_comp]
  map_zero' := by
    apply End.ext
    apply p.ev_ext
    intro a
    change p.shift _ 0 ≫ _ = 0 ≫ _
    rw [shift_ev, mul_zero, map_zero, zero_comp]
  map_mul' a b := by
    apply End.ext
    apply p.ev_ext
    intro c
    change p.shift _ (a*b) ≫ _ = (p.shift _ b ≫ p.shift _ a) ≫ _
    rw [shift_ev, assoc, shift_ev, shift_ev, mul_assoc]
  map_add' a b := by
    apply End.ext
    apply p.ev_ext
    intro c
    change p.shift _ (a+b) ≫ _ = (p.shift _ a + p.shift _ b) ≫ _
    rw [shift_ev, Preadditive.add_comp, shift_ev, shift_ev, mul_add, map_add]
  commutes' r := by
    apply End.ext
    apply p.ev_ext
    intro c
    change p.shift _ _ ≫ _ = (r • 𝟙 _) ≫ _
    rw [shift_ev, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Linear.smul_comp, id_comp]

def cofreeObj (X : C) : ModuleObjects k K C := ⟨p.dual.obj X, p.corepresentation X⟩

@[reassoc] theorem cofree_comm (f : X ⟶ Y) (a : K) :
    p.shift X a ≫ p.dual.map f = p.dual.map f ≫ p.shift Y a := by
  apply p.ev_ext
  intro b
  rw [assoc, map_ev, shift_ev_assoc, assoc, shift_ev, map_ev]

variable (C) in
/-- The actual right adjoint in §5. -/
def cofree : C ⥤ ModuleObjects k K C where
  obj := p.cofreeObj
  map f := ⟨p.dual.map f, p.cofree_comm f⟩
  map_id X := ext (p.ev_ext fun v => (p.map_ev (𝟙 X) v).trans
    ((comp_id _).trans (id_comp _).symm))
  map_comp f g := ext (p.ev_ext fun v => by
    change p.dual.map (f ≫ g) ≫ _ = (p.dual.map f ≫ p.dual.map g) ≫ _
    rw [map_ev, assoc, map_ev, map_ev_assoc])

end DualFamily

end CatLib.ModuleObjects
