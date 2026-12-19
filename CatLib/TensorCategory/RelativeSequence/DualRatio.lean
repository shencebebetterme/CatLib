/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:47:23 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularEvaluation
public import CatLib.TensorCategory.RelativeSequence.IntegralRatio
public import CatLib.TensorCategory.Factorization.Regular

/-! # The integral dimension ratio via the regular dual -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
attribute [local instance] regularLinearModuleCategory
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D C] [LinearModuleCategory D C k]
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q C U}
open MonoidalOpposite
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
/-- Etingof–Gelaki 2.16 in the dual tensor models of (8), with L the
regular C-module. Only transitivity is needed on the original side.
No kernel, normality or exactness of the dual sequence is assumed. -/
theorem integral_of_dual [i.Full] (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (eval : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (res : RestrictionModel i T S b.equiv) (ext : Extends j S) :
    IsIntegral ℤ (globalFPDim k B / (globalFPDim k A * globalFPDim k C)) := by
  let := RingCategory.simpleUnit (C := C) k
  have tc : TransitiveAction C C := FiniteFactorization.regular_transitive k
  have td := c.transitive (ModuleWeight.exact k tc) eval
  have tu := res.transitive ext (ModuleWeight.exact k ta) (ModuleWeight.exact k tb)
  obtain ⟨full,faith⟩ := c.regular eval
  have nc : ¬ IsZero (𝟙_ C) := Simple.not_isZero _
  have nn : ∃ x : N, ¬ IsZero x := by
    obtain ⟨y,hy⟩ := m
    exact ⟨(slice T).obj y,slice_nonzero hy⟩
  have h := ext.integral_ratio td tu (𝟙_ C) nc
  rwa [b.dimension tb nn,c.dimension tc ⟨_,nc⟩,a.dimension ta m,mul_comm (globalFPDim k C)] at h
end CatLib.RelativeSequence
