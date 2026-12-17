/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularActionLinear
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Module.ReverseAlgebraModules

/-! # Separability detected by module categories

Over an algebraically closed field of characteristic zero, either
`C_A` or its left-module counterpart detects separability of `A`.
The converse uses semisimplicity of the full dual, including the
decomposable case. See ENO, *On fusion categories*, Theorem 2.18.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [FusionCategory k C]

/-- An algebra object in fusion `C` is separable exactly when its category
`C_A` of right modules is semisimple. -/
theorem RightModules.separable_iff_semisimple (A : Mon C) :
    IsSeparableAlgebraObject A.X ↔ ∀ m : RightModules A.X, IsFiniteSemisimple m := by
  refine ⟨RightModules.semisimple_of_fusion k, fun ss => ?_⟩
  let := RightModules.finiteAbelian k A
  let D := DualModuleCategory C (RightModules A.X) k
  let := DualModuleCategory.multifusion (C := C) k ss
  let := (DualModuleCategory.multifusion (C := C) k ss).rigid
  exact (DualModuleCategory.separable_iff_semisimple k A).2 (IsMultifusionCategory.semisimple (C := D) (k := k))

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Semisimplicity of left modules `{}_A C` also detects separability.
Reversing the tensor order exchanges the two section identities. -/
theorem LeftActionModules.separable_iff_semisimple (A : Mon C) :
    IsSeparableAlgebraObject A.X ↔ ∀ m : LeftActionModules C A.X, IsFiniteSemisimple m := by
  constructor
  · exact fun h => LeftActionModules.semisimple C A.X k h (IsMultifusionCategory.semisimple (k := k))
  · intro ss
    let := FusionCategory.reverseTensor (C := C) (k := k)
    let B := (MonObj.mopEquiv C).functor.obj A
    let e := RightModules.unmopEquivalence B.X
    let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    exact IsSeparableAlgebraObject.unmop B.X <| (RightModules.separable_iff_semisimple k B).2
      (isFiniteSemisimple_of_equivalence e ss)

end CatLib
