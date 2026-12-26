/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:08:13 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Module.Dimension.Regular
public import CatLib.TensorCategory.RelativeSequence.Dimension

/-! # The coefficient of the regular module class

With the normalization in Etingof–Gelaki §2.6, the multiplier in
Proposition 2.10 is √α. The multiplier α in Theorem 2.11 is correct
because two module dimensions occur there.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory ModuleWeight ModuleInternalHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v l
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
    (e : Extends i T) (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    {d : M → ℝ} {w : N → ℝ} (a : Normalized k A d) (b : Normalized k B w)

local notation "r" => globalFPDim k B / (globalFPDim k A * globalFPDim k C)

include e ta tb a b

theorem Extends.slice_dimension_sq (m : M) :
    w ((slice T).obj m) ^ 2 = (r) * d m ^ 2 := by
  by_cases z : IsZero m
  · let : (slice T).Additive := T.tensor.additiveRight _
    rw [b.zero ((slice T).map_isZero z),a.zero z]
    ring
  choose H h using fun y => exists_rep (C := A) k m y
  choose K t using fun y => exists_rep (C := B) k ((slice T).obj m) y
  have eq := e.ratio (fun y => (h y).some) (fun y => (t y).some) ta tb z m
  rw [a.internal_dim ta z (h m).some,b.internal_dim tb (slice_nonzero z) (t _).some] at eq
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  rw [div_mul_eq_mul_div,eq_div_iff pos.ne',sq,sq,mul_comm (_ * _) (globalFPDim k A * _)]
  exact eq.symm

/-- Corrected Proposition 2.10, on all exterior objects. At simples these
are precisely the coefficients of the projective covers in the regular class. -/
theorem Extends.regular_coefficient (X : C) (m : M) :
    w (T.tensor.obj.obj (X,m)) = √(r) * (fpDim k X * d m) := by
  have p : 0 ≤ w ((slice T).obj m) := by
    by_cases z : IsZero ((slice T).obj m)
    · exact (b.zero z).ge
    exact (b.pos z).le
  have q : 0 ≤ d m := by
    by_cases z : IsZero m
    · exact (a.zero z).ge
    exact (a.pos z).le
  have h := congrArg Real.sqrt (e.slice_dimension_sq ta tb a b m)
  rw [Real.sqrt_sq p,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq q] at h
  rw [e.exterior b.toPositive tb X m,h]
  ring

/-- At the unit slice, the printed coefficient in Proposition 2.10 is
correct for even one nonzero object exactly at index one. -/
theorem Extends.printed_coefficient_iff {m : M} (hm : ¬ IsZero m) :
    w ((slice T).obj m) = (r) * d m ↔ (r) = 1 := by
  have h : w ((slice T).obj m) = √(r) * d m := by
    have q := e.regular_coefficient ta tb a b (𝟙_ C) m
    rw [fpDim_unit,one_mul] at q
    exact q
  have p := div_pos (QuasiTensorStructure.global_dimension_pos (D := B) k)
    (mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
      (QuasiTensorStructure.global_dimension_pos (D := C) k))
  rw [h,mul_left_inj' (a.pos hm).ne',Real.sqrt_eq_iff_mul_self_eq p.le p.le]
  constructor
  · intro eq
    exact mul_left_cancel₀ p.ne' (eq.symm.trans (mul_one _).symm)
  · intro eq
    rw [eq,mul_one]

end CatLib.RelativeSequence
