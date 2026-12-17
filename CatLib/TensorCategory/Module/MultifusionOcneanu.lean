/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:45:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionSandwich
public import CatLib.TensorCategory.Module.MultifusionHochschildVanishing

/-! # Unconditional Ocneanu vanishing for multifusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory Limits MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
local notation "Env" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "T" => DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ

/-- The alternating sum defines a differential on all multifusion tensor cochains. -/
theorem multifusionBoundaryLaws : TensorBoundaryLaws k C := by
  let := multifusionAction k C
  let := multifusionLinearModule k C
  let : (actionRight (Env) (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _
  exact tensorBoundaryLaws k (multifusionInternalHom (E := (Env)) k (𝟙_ C)) (T) (multifusionRegularEnvelopingAction k C)

/-- The ordinary cochain complex with endomorphisms of the n-ary tensor product as its terms. -/
abbrev multifusionTensorComplex := tensorComplex k C (multifusionBoundaryLaws k C)

/-- EGNO Theorem 9.1.3. The Davydov–Yetter cohomology of a multifusion category
over an algebraically closed field of characteristic zero vanishes above degree zero. -/
theorem ocneanu_multifusion [CharZero k] {n : ℕ} (hn : 0 < n) :
    IsZero ((multifusionTensorComplex k C).homology n) := by
  let := multifusionAction k C
  let := multifusionLinearModule k C
  exact multifusion_tensorComplex_isZero k (T) (multifusionRegularEnvelopingAction k C) (multifusionBoundaryLaws k C) hn

end CatLib.InternalHochschild
