/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:38:17 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.RelativeSequence.Product

/-! # The dimension ratio of a relative sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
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

variable {m : M} {H : M → A} {K : N → B} (t : ∀ n, ModuleInternalHom A m n (H n))
    (u : ∀ n, ModuleInternalHom B ((slice T).obj m) n (K n))

omit [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
private theorem projective_sum [Fintype (SimpleClass N)] [Fintype (SimpleClass M)]
    (a : M → ℝ) (d : N → ℝ) (r : ℝ) (iso : ∀ {x y}, (x ≅ y) → d x = d y)
    (h : ∀ X n, d (T.tensor.obj.obj (X,n)) = fpDim k X * (r * a n)) :
    (∑ j : SimpleClass N, d ((SimpleProjectiveCovers.choose k N).obj j) * d j.rep) =
      globalFPDim k C * (r ^ 2 *
        ∑ j : SimpleClass M, a ((SimpleProjectiveCovers.choose k M).obj j) * a j.rep) := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [globalFPDim_eq_sum,← Equiv.sum_comp T.exteriorSimpleEquiv,
    Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iso (T.exteriorSimpleRepIso (x,y)),
    iso (T.exteriorProjectiveCoverIso (SimpleProjectiveCovers.choose k C)
      (SimpleProjectiveCovers.choose k M) (SimpleProjectiveCovers.choose k N) (x,y)),h,h]
  ring

variable (e : Extends i T) (ta : TransitiveAction A M) (tb : TransitiveAction B N)

include e ta tb t u in
/-- Etingof–Gelaki, Theorem 2.11(iv), with the product of module
dimensions expressed as the FP dimension of the internal Hom over A. -/
theorem Extends.ratio (hm : ¬ IsZero m) (n : M) :
    globalFPDim k B * fpDim k (H n) =
      globalFPDim k A * globalFPDim k C * fpDim k (K ((slice T).obj n)) := by
  let := FiniteAbelianCategory.finite_simples (C := N) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := M) (k := k)
  let := Fintype.ofFinite (SimpleClass N)
  let := Fintype.ofFinite (SimpleClass M)
  have a := positive_internal k t ta hm
  have b := positive_internal k u tb (slice_nonzero hm)
  obtain ⟨r,h⟩ := e.factor b tb ta a
  have j (y : M) : fpDim k (K ((slice T).obj y)) = r * fpDim k (H y) := by
    have z := h (𝟙_ C) y
    rw [fpDim_unit,one_mul] at z
    exact z
  have p := projective_sum (T := T) (fun y => fpDim k (H y)) (fun y => fpDim k (K y)) r b.iso h
  rw [← normalization k u _ (ModuleWeight.exact k tb),
    ← normalization k t _ (ModuleWeight.exact k ta)] at p
  have dim : globalFPDim k B = globalFPDim k A * globalFPDim k C * r := by
    apply mul_right_cancel₀ (end_pos k u (slice_nonzero hm)).ne'
    rw [p,j]
    ring
  rw [j,dim,mul_assoc]

end RelativeSequence
end CatLib
