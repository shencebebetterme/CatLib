/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:09:02 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularClass
public import CatLib.TensorCategory.RelativeSequence.ProjectiveImage

/-! # The image of the regular projective class, Etingof–Gelaki 2.11

Use coordinates on projective functors indexed by a simple in the source
and a simple in the target. Evaluation on the first simple yields the
corresponding column, and Hom to the second counts its projective covers.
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

section
omit [FiniteAbelianCategory k M] in
/-- A regular projective sum acting on m, tested against n. -/
theorem regular_entry [Fintype (SimpleClass A)] (P : SimpleProjectiveCovers A)
    (m n : M) {X : A} (u : ModuleInternalHom A m n X) :
    (∑ j : SimpleClass A, (Module.finrank k (P.obj j ⊙ₗ m ⟶ n) : ℝ) * fpDim k j.rep) =
      fpDim k X := by
  let : (actionRight A m).Additive := Functor.additive_of_preserves_binary_products _
  rw [P.fpDim_sum_hom k]
  refine Finset.sum_congr rfl fun j _ => ?_
  choose H h using fun y => exists_rep (C := A) k m y
  let t := fun y => (h y).some
  let f := (Linear.homCongr k (Iso.refl (P.obj j)) (u.uniqueUpToIso (t n))).trans
    (LinearAdjunction.homEquiv k (actionAdjunction t) (P.obj j) n)
  rw [show Module.finrank k (P.obj j ⊙ₗ m ⟶ n) = Module.finrank k (P.obj j ⟶ X)
    from f.finrank_eq.symm]
end

variable [Fintype (SimpleClass B)] (P : SimpleProjectiveCovers B)

include e ta tb a in
/-- Theorem 2.11(i). The coefficient of the probe from the cover of
m to the exterior cover of (X,n) is α dim(X) d(m) d(n). -/
theorem Extends.regular_image (X : C) (m n : M) (hm : ¬ IsZero m) :
    (∑ j : SimpleClass B, (Module.finrank k
      (P.obj j ⊙ₗ (slice T).obj m ⟶ T.tensor.obj.obj (X,n)) : ℝ) * fpDim k j.rep) =
        (r) * (fpDim k X * (d m * d n)) := by
  obtain ⟨w,b⟩ := exists_normalized k tb ⟨_,slice_nonzero (T := T) hm⟩
  obtain ⟨Y,⟨y⟩⟩ := exists_rep (C := B) k ((slice T).obj m) (T.tensor.obj.obj (X,n))
  have t := e.regular_coefficient ta tb a b
  have u := t (𝟙_ C) m
  rw [fpDim_unit,one_mul] at u
  have p := div_pos (QuasiTensorStructure.global_dimension_pos (D := B) k)
    (mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
      (QuasiTensorStructure.global_dimension_pos (D := C) k))
  rw [regular_entry P _ _ y,b.internal_dim tb (slice_nonzero hm) y,t]
  change w ((slice T).obj m) * _ = _
  rw [show w ((slice T).obj m) = √(r) * d m from u]
  linear_combination (fpDim k X * d m * d n) * Real.sq_sqrt p.le

include e ta tb a in
/-- The same coefficient expressed through the action of the regular class
of A, without choosing a normalization of the dual module category. -/
theorem Extends.regular_image_eq [Fintype (SimpleClass A)] (Q : SimpleProjectiveCovers A)
    (X : C) (m n : M) (hm : ¬ IsZero m) :
    (∑ j : SimpleClass B, (Module.finrank k
      (P.obj j ⊙ₗ (slice T).obj m ⟶ T.tensor.obj.obj (X,n)) : ℝ) * fpDim k j.rep) =
    (r) * (fpDim k X *
      ∑ j : SimpleClass A, (Module.finrank k (Q.obj j ⊙ₗ m ⟶ n) : ℝ) * fpDim k j.rep) := by
  obtain ⟨Y,⟨y⟩⟩ := exists_rep (C := A) k m n
  rw [e.regular_image ta tb a P X m n hm,regular_entry Q _ _ y,a.internal_dim ta hm y]

include e ta tb a in
/-- Theorem 2.11(ii)–(iii). At the cover of the tensor unit the multiplicities
dominate those of F(R_A). All other coefficients are nonnegative. -/
theorem Extends.unit_summand [i.Full] [Fintype (SimpleClass A)] (Q : SimpleProjectiveCovers A)
    (m n : M) (hm : ¬ IsZero m) :
    1 ≤ (r) ∧
      (∑ j : SimpleClass A, (Module.finrank k (Q.obj j ⊙ₗ m ⟶ n) : ℝ) * fpDim k j.rep) ≤
        ∑ j : SimpleClass B, (Module.finrank k
          (P.obj j ⊙ₗ (slice T).obj m ⟶ T.tensor.obj.obj (𝟙_ C,n)) : ℝ) * fpDim k j.rep := by
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  have h := (one_le_div pos).mpr (e.dimension ta tb ⟨m,hm⟩).1
  refine ⟨h,?_⟩
  rw [e.regular_image_eq ta tb a P Q _ m n hm,fpDim_unit,one_mul]
  apply le_mul_of_one_le_left _ h
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (fpDim_of_nonzero k (Simple.not_isZero _)).le

end CatLib.RelativeSequence
