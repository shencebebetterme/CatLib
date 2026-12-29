/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:18:57 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonStructures

/-! # Ribbon traces under a change of ribbon structure

A tensor automorphism of order dividing two changes the twist on a simple
by its scalar on that simple. The S-matrix acquires the same factors on
both its rows and its columns.
-/

@[expose] public section
namespace CatLib.RibbonStructure

open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C]
  (r : RibbonStructure C) (a : ↥(involutiveTensorAut C))

omit [MonoidalPreadditive C] [IsFusionCategory k C] in
/-- On an object on which the automorphism acts by a scalar, that scalar
multiplies the twist. -/
theorem twist_parameterize {X : C} {x : k} (hx : a.val.asIso.hom.app X = x • 𝟙 X) :
    (r.parameterize a).θ.hom.app X = x • r.θ.hom.app X := by
  change r.θ.hom.app X ≫ a.val.asIso.hom.app X = _
  rw [hx, Linear.comp_smul]
  exact congrArg (x • ·) (Category.comp_id _)

/-- The ribbon trace scales by the same factor as the twist. -/
theorem ribbonTrace_parameterize {X : C} {x : k} (hx : a.val.asIso.hom.app X = x • 𝟙 X)
    (f : X ⟶ X) :
    ribbonTrace k (r.parameterize a) X f = x * ribbonTrace k r X f := by
  rw [← smul_eq_mul, ← map_smul]
  apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
  change (r.parameterize a).trace f = r.trace (x • f)
  apply End.ext
  rw [trace_eq_closure, trace_eq_closure, twist_parameterize k r a hx,
    Linear.comp_smul, Linear.smul_comp]

/-- The two meridians in the Hopf link contribute one scalar apiece. -/
theorem sMatrix_parameterize (i j : SimpleClass C) {x y : k}
    (hx : a.val.asIso.hom.app i.rep = x • 𝟙 i.rep)
    (hy : a.val.asIso.hom.app j.rep = y • 𝟙 j.rep) :
    (r.parameterize a).sMatrix k i j = x * y * r.sMatrix k i j := by
  rw [sMatrix_apply, sMatrix_apply]
  apply ribbonTrace_parameterize k r a
  let := a.property.1
  rw [component_tensor, hx, hy]
  simp [tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

/-- Scalar twists of simples after changing the ribbon structure. -/
theorem twistScalar_parameterize [IsAlgClosed k] (i : SimpleClass C) {x : k}
    (hx : a.val.asIso.hom.app i.rep = x • 𝟙 i.rep) :
    twistScalar k (r.parameterize a) i = x * twistScalar k r i := by
  apply smul_left_injective k (id_nonzero i.rep)
  dsimp only
  rw [twistScalar_smul_id, twist_parameterize k r a hx, mul_smul, twistScalar_smul_id]

end CatLib.RibbonStructure
