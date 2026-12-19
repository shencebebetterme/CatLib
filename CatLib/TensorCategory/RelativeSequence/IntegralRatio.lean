/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:45:06 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularOrbit
public import CatLib.TensorCategory.RegularImageConsequences

/-! # Algebraic integrality of the relative index at a fully faithful orbit -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory GrothendieckRing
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
set_option backward.isDefEq.respectTransparency false
/-- An object of the numerator category realizes the ratio, without
assuming that the sequence is normal or has the prescribed kernel. -/
theorem Extends.realized_ratio (e : Extends i T) (ta : TransitiveAction A M)
    (tb : TransitiveAction B N) (x : M) (hx : ¬ IsZero x)
    [(actionRight A x).Full] [(actionRight A x).Faithful] :
    ∃ Y : B, globalFPDim k B / (globalFPDim k A * globalFPDim k C) = fpDim k Y := by
  choose U t using fun n => exists_rep (C := A) k x n
  choose V u using fun n => exists_rep (C := B) k ((slice T).obj x) n
  let a := fun n => (t n).some
  let b := fun n => (u n).some
  have r := e.ratio a b ta tb hx x
  rw [fpDim_iso k ((a x).uniqueUpToIso (unitEnd A x)),fpDim_unit,mul_one] at r
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  exact ⟨V ((slice T).obj x),(div_eq_iff pos.ne').mpr (r.trans (mul_comm _ _))⟩

theorem Extends.integral_ratio (e : Extends i T) (ta : TransitiveAction A M)
    (tb : TransitiveAction B N) (x : M) (hx : ¬ IsZero x)
    [(actionRight A x).Full] [(actionRight A x).Faithful] :
    IsIntegral ℤ (globalFPDim k B / (globalFPDim k A * globalFPDim k C)) := by
  obtain ⟨Y,h⟩ := e.realized_ratio ta tb x hx
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  rw [h,fpDim_eq_dimensionCharacter]
  exact (compositionPositiveBasis k).fpDim_integral (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) _
end CatLib.RelativeSequence
