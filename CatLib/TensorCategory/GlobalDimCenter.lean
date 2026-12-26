/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The global dimension of the Drinfeld centre of a fusion category is the square of the global
dimension of the category.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionCount.Properties
public import CatLib.TensorCategory.Center.Regular
public import CatLib.TensorCategory.GlobalDimSpherical.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The global dimension of the Drinfeld centre -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The dimension computation uses fusion of the centre, in any characteristic. -/
theorem globalDim_drinfeldCenter_of_isFusion (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [AdmitsFusion k C]
    [RightRigidCategory (DrinfeldCenter C)] [hZ : AdmitsFusion k (DrinfeldCenter C)] :
    globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 := by
  classical
  obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  have hC : AdmitsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_admits k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := (AdmitsTensor.unit_scalars (k := k) (C := C))
  have hunitZ : Function.Bijective (algebraMap k (End (𝟙_ (DrinfeldCenter C)))) := (AdmitsTensor.unit_scalars (k := k) (C := DrinfeldCenter C))
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  -- the simple objects of `C` with their two-sided duals
  let ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.rep).some
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.rep := fun a => exactPairingCongrRight (ψ a)
  have hL : ∀ a : SimpleClass C, Pivotal.leftTrace a.rep (X' a) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual ((ψ a).invᘁ)) • 𝟙 _ := fun a => by
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hR : ∀ a : SimpleClass C, Pivotal.rightTrace a.rep (X' a) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual (ψ a).hom) • 𝟙 _ := fun a => by
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hdR : ∀ a : SimpleClass C, endScalar k (quantumTraceToDoubleDual (ψ a).hom) ≠ 0 := fun a =>
    left_ne_zero_of_mul (endScalar_quantumTrace_mul_ne_zero k (ψ a))
  -- the simple objects of the centre with their two-sided duals
  let ψZ : ∀ a : SimpleClass (DrinfeldCenter C),
      a.rep ≅ ((a.repᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.rep).some
  let Y' : SimpleClass (DrinfeldCenter C) → DrinfeldCenter C := fun a => (a.rep)ᘁ
  let _ : ∀ a : SimpleClass (DrinfeldCenter C), ExactPairing (Y' a) a.rep := fun a =>
    exactPairingCongrRight (ψZ a)
  have hDL : ∀ a : SimpleClass (DrinfeldCenter C), Pivotal.leftTrace a.rep (Y' a) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual ((ψZ a).invᘁ)) • 𝟙 _ := fun a => by
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunitZ _).symm
  have hDR : ∀ a : SimpleClass (DrinfeldCenter C), Pivotal.rightTrace a.rep (Y' a) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual (ψZ a).hom) • 𝟙 _ := fun a => by
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunitZ _).symm
  -- the two global dimensions as sums of products of left and right dimensions
  have e : globalDim k C = ∑ a : SimpleClass C,
      endScalar k (quantumTraceToDoubleDual ((ψ a).invᘁ)) * endScalar k (quantumTraceToDoubleDual (ψ a).hom) := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      squaredNorm_eq_mul_of_exactPairing k a.rep (X' a) (hL a) (hR a)
  have eZ : globalDim k (DrinfeldCenter C) = ∑ a : SimpleClass (DrinfeldCenter C),
      endScalar k (quantumTraceToDoubleDual ((ψZ a).invᘁ)) * endScalar k (quantumTraceToDoubleDual (ψZ a).hom) := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      squaredNorm_eq_mul_of_exactPairing k a.rep (Y' a) (hDL a) (hDR a)
  rw [e, eZ]
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact CenterInduction.sum_leftTrace_mul_rightTrace_drinfeldCenter X'
    (isSplitSemisimple_out k hC) SimpleClass.id_out_ne_zero (id_nonzero _) _ _ hL hR hdR
    _ Y' (isSplitSemisimple_out k hZ) SimpleClass.id_out_ne_zero _ _ hDL hDR

end CatLib.TensorCategory
