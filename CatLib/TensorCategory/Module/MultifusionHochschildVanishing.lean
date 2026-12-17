/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:40:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildChainComparison
public import CatLib.TensorCategory.Module.HochschildMultifusionAlgebra
public import CatLib.TensorCategory.Module.HochschildSeparable

/-! # Davydov–Yetter vanishing from the canonical separable algebra (EGNO 9.1.3) -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory Limits MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
section
variable [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [MonoidalLeftAction E C]
  [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)

include T r in
/-- Vanishing for the actual n-ary tensor-functor complex whenever the canonical
internal algebra is separable. This step does not require a semisimple category. -/
theorem tensorComplex_isZero_of_separable (sep : IsSeparableAlgebraObject h.endAlgebra.X)
    (L : TensorBoundaryLaws k C) (n : ℕ) : IsZero ((tensorComplex k C L).homology (n+1)) := by
  have zero := isZero_homology_of_separable h.endAlgebra k (Bimod.regular h.endAlgebra) sep n
  let := ModuleCat.subsingleton_of_isZero zero
  let := (tensorCohomologyEquiv k h T r (n+1)).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _
end

section
variable [MultifusionCategory k C] [MultifusionCategory k E] [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)

include T r in
/-- EGNO 9.1.3 for the regular enveloping action of an arbitrary multifusion category.
The tensor unit of C may be decomposable. -/
theorem multifusion_tensorComplex_isZero [IsAlgClosed k] [CharZero k] (L : TensorBoundaryLaws k C)
    {n : ℕ} (hn : 0 < n) : IsZero ((tensorComplex k C L).homology n) := by
  let : (actionRight E (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact tensorComplex_isZero_of_separable k (multifusionInternalHom (E := E) k (𝟙_ C))
    T r (multifusionCanonical_separable k T r) L m
end

end CatLib.InternalHochschild
