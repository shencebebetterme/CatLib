/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:41:16 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ratio
public import CatLib.TensorCategory.RelativeSequence.Kernel

/-! # The dimension criterion for exactness relative to a module category -/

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
open TensorFunctor

variable {m : M} {H : M → A} {K : N → B} (t : ∀ n, ModuleInternalHom A m n (H n))
    (u : ∀ n, ModuleInternalHom B ((slice T).obj m) n (K n))

variable (e : Extends i T) [i.Full]

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
include e t u in
theorem Extends.compare (n : M) :
    fpDim k (H n) ≤ fpDim k (K ((slice T).obj n)) ∧
      (i.essImage (K ((slice T).obj n)) ↔ fpDim k (H n) = fpDim k (K ((slice T).obj n))) := by
  let := colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let b := Adjunction.ofIsLeftAdjoint i
  let Y := K ((slice T).obj n)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := Fintype.ofFinite (SimpleClass A)
  let P := SimpleProjectiveCovers.choose k A
  let : (actionRight A m).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight B ((slice T).obj m)).Additive := Functor.additive_of_preserves_binary_products _
  have eq : fpDim k (H n) = fpDim k (i.obj (i.rightAdjoint.obj Y)) := by
    rw [(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      P.fpDim_sum_hom k,P.fpDim_sum_hom k (i.rightAdjoint.obj Y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    let X := P.obj j
    let E : (X ⟶ H n) ≃ₗ[k] (X ⟶ i.rightAdjoint.obj Y) :=
      (LinearAdjunction.homEquiv k (actionAdjunction t) X n).trans
        ((sliceHom T (X ⊙ₗ m) n).trans
          ((Linear.homCongr k (e.restrict X m).some.symm (Iso.refl _)).trans
            ((LinearAdjunction.homEquiv k (actionAdjunction u) (i.obj X) ((slice T).obj n)).symm.trans
              (LinearAdjunction.homEquiv k b X Y).symm)))
    rw [E.finrank_eq]
  let f := b.counit.app Y
  let : Mono f := mono_counit k b Y
  rw [eq,← counit_iso_iff k b]
  exact ⟨fpDim_le_of_mono k f,fun _ => fpDim_iso k (asIso f),
    fun h => isIso_of_mono_of_fpDim_eq k f h⟩

include e in
/-- Etingof–Gelaki, Theorems 2.11(iii) and 3.4. Dominance is used
through transitivity of the action on C ⊠ M. -/
theorem Extends.dimension (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (nz : ∃ m : M, ¬ IsZero m) :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B ∧
      ((Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X) ↔
        globalFPDim k B = globalFPDim k A * globalFPDim k C) := by
  rw [e.normal_iff nz]
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  obtain ⟨m,hm⟩ := nz
  choose U t using fun n => exists_rep (C := A) k m n
  choose V u using fun n => exists_rep (C := B) k ((slice T).obj m) n
  let a := fun n => (t n).some
  let b := fun n => (u n).some
  have p := end_pos k a hm
  have r := e.ratio a b ta tb hm m
  have c := e.compare a b m
  refine ⟨(mul_le_mul_iff_left₀ p).mp ?_,fun h => (mul_left_inj' p.ne').mp ?_,?_⟩
  · rw [r]
    exact mul_le_mul_of_nonneg_left c.1 pos.le
  · rw [r,← c.2.mp (h m hm m _ (b _))]
  intro dim x hx y Y s
  choose U' t' using fun n => exists_rep (C := A) k x n
  choose V' u' using fun n => exists_rep (C := B) k ((slice T).obj x) n
  let a' := fun n => (t' n).some
  let b' := fun n => (u' n).some
  have eq := e.ratio a' b' ta tb hx y
  rw [dim] at eq
  obtain ⟨Z,⟨g⟩⟩ := (e.compare a' b' y).2.mpr (mul_left_cancel₀ pos.ne' eq)
  exact ⟨Z,⟨g ≪≫ (b' _).uniqueUpToIso s⟩⟩

end RelativeSequence
end CatLib
