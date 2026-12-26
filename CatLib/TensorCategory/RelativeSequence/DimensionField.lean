/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:11:40 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Factorization.WeakIntegrality
public import CatLib.TensorCategory.RelativeSequence.Dimension

/-! # Fields of Frobenius–Perron dimensions in relative extensions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace FiniteTensorCategory

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B]
    [FiniteTensorCategory k B]

/-- A field containing all object dimensions, using the real FP character
followed by the standard inclusion into the complex numbers. -/
def DimensionsIn (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B]
    [FiniteTensorCategory k B] (K : IntermediateField ℚ ℂ) : Prop :=
  ∀ X : B, (fpDim k X : ℂ) ∈ K

theorem integral_iff_dimensionsIn :
    (SimpleProjectiveCovers.choose k B).IsIntegral k ↔
      DimensionsIn k B ⊥ := by
  constructor
  · intro b X
    obtain ⟨t⟩ := LocallyFinite.finite_length (k:=k) X
    induction t with
    | @zero Z z => rw [(fpDim_eq_zero_iff k Z).mpr z,Complex.ofReal_zero]; exact zero_mem _
    | snoc S h simple _ ih =>
      obtain ⟨n,e⟩ := b (SimpleClass.of S.X₃)
      change fpDim k _ = _ at e
      rw [fpDim_iso k (SimpleClass.repOfIso _)] at e
      rw [fpDim_shortExact k S h,Complex.ofReal_add,e,Complex.ofReal_natCast]
      exact add_mem ih (natCast_mem _ _)
  exact fun b j => FiniteFactorization.fpDim_nat_of_mem_bot _ (b j.rep)

end FiniteTensorCategory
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


variable (e : Extends i T) (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (nz : ∃ m : M, ¬ IsZero m)
include e ta tb nz

theorem Extends.dimensionsIn (K : IntermediateField ℚ ℂ) :
    DimensionsIn k B K ↔ DimensionsIn k A K ∧ DimensionsIn k C K := by
  obtain ⟨m,nm⟩ := nz
  choose U t using fun n => exists_rep (C := A) k m n
  choose V u using fun n => exists_rep (C := B) k ((slice T).obj m) n
  have a := positive_internal k (fun n => (t n).some) ta nm
  have b := positive_internal k (fun n => (u n).some) tb (slice_nonzero (T:=T) nm)
  have nonzero := (b.pos (slice_nonzero (T:=T) nm)).ne'
  constructor
  · intro hb
    constructor
    · intro X
      rw [← (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k X]
      exact hb _
    · intro X
      have l := K.div_mem (hb (V (T.tensor.obj.obj (X,m)))) (hb (V ((slice T).obj m)))
      rw [← Complex.ofReal_div,e.exterior b tb X m,mul_div_cancel_right₀ _ nonzero] at l
      exact l
  rintro ⟨ha,hc⟩
  obtain ⟨r,fac⟩ := e.factor b tb ta a
  have ex : fpDim k (V ((slice T).obj m)) = r * fpDim k (U m) := by
    have eq := fac (𝟙_ C) m
    rw [fpDim_unit,one_mul] at eq
    exact eq
  have nr : r ≠ 0 := fun z => nonzero (by rw [ex,z,zero_mul])
  have all (Y : N) : ((fpDim k (V Y) / r : ℝ) : ℂ) ∈ K := by
    obtain ⟨s⟩ := LocallyFinite.finite_length (k:=k) Y
    induction s with
    | @zero Z z => rw [b.zero z,zero_div,Complex.ofReal_zero]; exact zero_mem _
    | snoc S h simple _ ih =>
      obtain ⟨⟨j,l⟩,eq⟩ := T.exteriorSimpleEquiv.surjective (SimpleClass.of S.X₃)
      let w := (SimpleClass.repOfIso S.X₃).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq.symm) ≪≫
        T.exteriorSimpleRepIso (j,l)
      rw [b.add S h,add_div,Complex.ofReal_add]
      apply add_mem ih
      rw [b.iso w,fac,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ nr,Complex.ofReal_mul]
      exact K.mul_mem (hc _) (ha _)
  intro X
  have l := K.div_mem (all (X ⊙ₗ (slice T).obj m)) (all ((slice T).obj m))
  rw [← Complex.ofReal_div,b.act,div_div_div_cancel_right₀ nr,mul_div_cancel_right₀ _ nonzero] at l
  exact l

theorem Extends.integral :
    (SimpleProjectiveCovers.choose k B).IsIntegral k ↔
      (SimpleProjectiveCovers.choose k A).IsIntegral k ∧
      (SimpleProjectiveCovers.choose k C).IsIntegral k := by
  simp only [integral_iff_dimensionsIn]
  exact e.dimensionsIn ta tb nz ⊥

end RelativeSequence
end CatLib
