/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:59:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ReynoldsUnimodular
public import CatLib.TensorCategory.Distinguished.UnimodularEquivalence
public import CatLib.TensorCategory.Factorization.Regular

/-! # Reynolds ideals of a unimodular finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Reynolds
open CategoryTheory MonoidalCategory MonoidalOpposite DualModuleCategory
open scoped Classical
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] [IsAlgClosed k] (C : Type (v+1)) [Category.{v} C]
    [FiniteTensorCategory k C]
local notation "D" => DualModuleCategory C C k

theorem dual_regular [Nonempty (SimpleClass C)] (u : IsUnimodularCategory C) (h : IsExactModuleAction C C)
    (hi : IsIndecomposableModuleCategory k C C) :
    letI ft := finiteTensorOfExact k h hi
    letI := ft.rigid
    letI := ft.abelian
    IsUnimodularCategory (DualModuleCategory C C k) := by
  let ft := finiteTensorOfExact k h hi
  let := ft.rigid
  let E : D ≌ C := (unmopEquiv _).trans (RightExactModuleFunctor.regularEquivalence k C C)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear k := ⟨fun _ _ => rfl⟩
  let e : E.functor.obj (𝟙_ D) ≅ 𝟙_ C := Iso.refl _
  let d := Radford.Pairing.transport k E e (Radford.pairing k u)
  exact (isUnimodularMultitensorCategory_iff k D).mp ⟨d⟩

/-- The special case of Corollary 6.5 for the regular action. -/
def regular (u : IsUnimodularCategory C) (n : ℕ) :
    Loewy.functions k C C n ≃ₗ[k] reynolds k C n := by
  let := RingCategory.simpleUnit (C := C) k
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let h := regularExactModuleAction C
  have tr : TransitiveAction C C := FiniteFactorization.regular_transitive k
  let hi := tr.indecomposable k
  exact ofUnimodular k C C h hi (dual_regular k C u h hi) n

end CatLib.ActionEnd.Reynolds
