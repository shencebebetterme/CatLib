/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:59:29 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionWeight
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear

/-!
# The dimension of the induction end along a tensor functor

For a tensor functor F : C ⥤ D the end is tested against projectives of D,
but the rank calculation for natural transformations uses the projective
covers of C. The two sums separate because F preserves FP dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory Limits GrothendieckRing FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F]

/-- The multiplicity formula for a projective test object. No projectivity
of the images of the simple objects is required. -/
theorem finrank_hom_induction [Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C)
    (split : IsSplit k C) (E V X : D) [Projective X]
    (e : (X ⟶ E) ≃ₗ[k] (F ⋙ tensorLeft X ⟶ F ⋙ tensorRight V)) :
    Module.finrank k (X ⟶ E) =
      ∑ i : SimpleClass C, Module.finrank k (X ⊗ F.obj i.rep ⟶ F.obj (P.obj i) ⊗ V) := by
  let q := IsTensorFunctor.toQuasiTensorStructure k F
  let : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
      fun S h => ⟨(q.exactSeq S h).exact, (q.exactSeq S h).mono_f⟩
  let : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
      fun S h => ⟨(q.exactSeq S h).exact, (q.exactSeq S h).epi_g⟩
  let := (tensorLeftAdjunction X (Xᘁ)).isRightAdjoint
  let n := P.natTransEquiv k split (F ⋙ tensorLeft X) (F ⋙ tensorRight V)
    (fun i => projective_tensor_right X (F.obj i.rep))
  rw [(e.trans n).finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- The dimension of an object representing the induction end. This
computation is independent of how its relative half-braiding is constructed. -/
theorem fpDim_of_inductionHomEquiv [IsAlgClosed k] (E V : D)
    (e : ∀ X : D, (X ⟶ E) ≃ₗ[k] (F ⋙ tensorLeft X ⟶ F ⋙ tensorRight V)) :
    fpDim k E = globalFPDim k C * fpDim k V := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  let P := SimpleProjectiveCovers.choose k C
  let Q := SimpleProjectiveCovers.choose k D
  have rank (i : SimpleClass D) := finrank_hom_induction k F P
    (split_of_isAlgClosed C k) E V (Q.obj i) (e (Q.obj i))
  rw [Q.fpDim_sum_hom k E]
  simp_rw [rank, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = (∑ j : SimpleClass C, P.fpDim k j.rep * P.fpDim k (P.obj j)) * fpDim k V
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (i : SimpleClass D) :
      Module.finrank k (Q.obj i ⊗ F.obj j.rep ⟶ F.obj (P.obj j) ⊗ V) =
      Module.finrank k (Q.obj i ⟶ (F.obj (P.obj j) ⊗ V) ⊗ (F.obj j.rep)ᘁ) :=
    (tensorRightHomLinearEquiv k (Q.obj i) (F.obj j.rep) ((F.obj j.rep)ᘁ)
      (F.obj (P.obj j) ⊗ V)).finrank_eq
  simp_rw [h]
  rw [← Q.fpDim_sum_hom k, fpDim_eq_dimensionCharacter, of_tensor, of_tensor, map_mul,
    map_mul, P.fpDim_eq_dimensionCharacter k, P.fpDim_eq_dimensionCharacter k,
    fpDim_eq_dimensionCharacter]
  have dual : dimensionCharacter k (of ((F.obj j.rep)ᘁ : D)) =
      dimensionCharacter k (of (F.obj j.rep)) := GrothendieckRing.fpDim_dual k (F.obj j.rep)
  have eq (Y : C) : dimensionCharacter k (of (F.obj Y)) = dimensionCharacter k (of Y) :=
    (IsTensorFunctor.toQuasiTensorStructure k F).fpDim_map k Y
  rw [dual, eq, eq]
  ring

end CatLib.RelativeCenter
