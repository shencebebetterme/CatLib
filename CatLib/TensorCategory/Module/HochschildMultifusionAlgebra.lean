/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:33:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalMultifusionFrobenius
public import CatLib.TensorCategory.Module.HochschildEnveloping

/-! # Separability of the canonical algebra in the regular multifusion envelope -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [MultifusionCategory k C] [MultifusionCategory k E] [MonoidalLeftAction E C] [LinearModuleCategory E C k]

omit [LinearModuleCategory E C k] in
/-- Exactness of an action with semisimple target. -/
theorem multifusionAction_exact : IsExactModuleAction E C := fun _ _ _ =>
  projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _

/-- Internal Hom from the tensor unit for the regular enveloping action. -/
abbrev multifusionInternalHom := HopfBimodule.internalHom (k := k) (C := C) (E := E) (multifusionAction_exact k)

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "J" => T.tensor.obj
local notation "h" => multifusionInternalHom (C := C) (E := E) k

include T r in
/-- In a multifusion category the canonical internal end is separable in characteristic
zero. The comparison to modules uses the two fully faithful choices of labelling the
second variable, C or its tensor reverse. -/
theorem multifusionCanonical_separable [IsAlgClosed k] [CharZero k] :
    IsSeparableAlgebraObject (endAlgebra ((h) (𝟙_ C))).X := by
  let K := (𝟭 C).prod (mopEquiv C).functor ⋙ (J)
  let e : K ⋙ actionRight E (𝟙_ C) ≅ tensor C := NatIso.ofComponents
    (fun p => r.orbit.app (p.1,mop p.2)) (by intro p q f; exact r.orbit.hom.naturality (f.1 ×ₘ (mopEquiv C).functor.map f.2))
  let W := HopfBimodule.comparisonEquivalence (h) (multifusionAction_exact k) K e
  let : W.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  apply CanonicalAlgebra.separable_of_semisimple_modules k
  exact isFiniteSemisimple_of_equivalence W.symm (IsMultifusionCategory.semisimple (k := k))

end CatLib.InternalHochschild
