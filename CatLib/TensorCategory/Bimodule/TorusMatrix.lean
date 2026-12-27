/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1446.
-/
module

public import CatLib.TensorCategory.Bimodule.InductionDual
public import CatLib.TensorCategory.AxisLoopCongruence
public import CatLib.Modular.Representation.Calculations

@[expose] public section
/-! # The torus matrix of induced multiplicities commutes with S and T

The axis exchange relation gives commutation with the inverse Hopf-link
matrix. Commutation with the Hopf-link matrix follows by multiplying by
its inverse and using the categorical global dimension formula.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj
attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [AdmitsFusion k C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

/-- The S-matrix exchanges `Z(b^∨, ·)` and `Z(·, i^∨)`. -/
theorem IsPremodular.sum_sMatrix_mul_inductionMultiplicity (hC : IsPremodular k θ)
    (S : SymmetricSeparability θ A) (i b : SimpleClass C) :
    ∑ c : SimpleClass C, sMatrix k θ i c *
        (Bimod.inductionMultiplicity k true false (Mon.mk A) (SimpleClass.dual k b).rep c.rep : k) =
      ∑ c : SimpleClass C,
        (Bimod.inductionMultiplicity k true false (Mon.mk A) c.rep (SimpleClass.dual k i).rep : k) *
          sMatrix k θ c b := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := AdmitsLocallyFinite.finite_hom
  obtain ⟨eb⟩ := SimpleClass.nonempty_dual_out_iso k b (b.repᘁ : C)
  obtain ⟨ei⟩ := SimpleClass.nonempty_dual_out_iso k i (i.repᘁ : C)
  refine Eq.trans ?_ ((hC.sum_sMatrix_mul_trace_leftAxisLoop k b i
    (μ[A] ≫ copairingComul S.copairing)).trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [inductionMultiplicity_congr k eb (Iso.refl _),
      inductionMultiplicity_dual_left k S hC.2 hfin]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [inductionMultiplicity_congr k (Iso.refl _) ei,
      inductionMultiplicity_dual_right k S hfin]

variable [DecidableEq (SimpleClass C)]

/-- The multiplicity matrix in the crossing convention for the torus. -/
noncomputable def torusMatrix (A : C) [MonObj A] : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun i j => (Bimod.inductionMultiplicity k true false (Mon.mk A) i.rep j.rep : k)

omit [AdmitsFusion k C] in
/-- The exchange formula on the two axes makes the induced multiplicities
commute with the S-matrix. -/
theorem IsModular.sMatrix_mul_torusMatrix (h : IsModular k θ) (S : SymmetricSeparability θ A) :
    sMatrix k θ * torusMatrix k A = torusMatrix k A * sMatrix k θ := by
  have := h.1.1
  let Z := torusMatrix k A
  have hRZ : dualSMatrix k θ * Z = Z * dualSMatrix k θ := by
    ext x y
    have e := h.1.sum_sMatrix_mul_inductionMultiplicity k S
      (SimpleClass.dual k y) (SimpleClass.dual k x)
    rw [SimpleClass.dual_dual, SimpleClass.dual_dual] at e
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc _ = ∑ c, Z c y * sMatrix k θ c (SimpleClass.dual k x) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [dualSMatrix_apply_eq_sMatrix, mul_comm, sMatrix_symm k θ _ c]
      _ = ∑ c, sMatrix k θ (SimpleClass.dual k y) c * Z x c := e.symm
      _ = _ := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [h.1.2.dualSMatrix_apply_eq_sMatrix_dual_right k, mul_comm, sMatrix_symm k θ _ c]
  apply (h.isUnit_dualSMatrix k).mul_left_inj.mp
  change sMatrix k θ * Z * dualSMatrix k θ = Z * sMatrix k θ * dualSMatrix k θ
  rw [Matrix.mul_assoc, ← hRZ, ← Matrix.mul_assoc, Matrix.mul_assoc Z, h.sMatrix_mul_dualSMatrix k,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end CatLib.TensorCategory

namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory MonObj
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
variable {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The entry at two objects whose twists are different scalars is zero. -/
theorem inductionMultiplicity_eq_zero_of_twist_ne [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (S : SymmetricSeparability θ A) {U V : C} {a c : k}
    (ha : θ.hom.app U = a • 𝟙 U) (hc : θ.hom.app V = c • 𝟙 V) (hne : a ≠ c) :
    Bimod.inductionMultiplicity k true false (Mon.mk A) U V = 0 := by
  rw [Bimod.inductionMultiplicity_eq_finrank_shift]
  have h : ∀ Φ : Bimod.shift (Bimod.crossing true U) (Center.ofBraidedObj V) (Bimod.regular (Mon.mk A)) ⟶
      Bimod.regular (Mon.mk A), Φ = 0 := fun Φ =>
    Bimod.shift_hom_eq_zero_of_twist_ne hθ S.form S.copairing S.zigzag_left S.symm_form ha hc hne Φ
  have : Subsingleton
      (Bimod.shift (Bimod.crossing true U) (Bimod.crossing false V)
          (Bimod.regular (Mon.mk A)) ⟶ Bimod.regular (Mon.mk A)) :=
    ⟨fun Φ Ψ => (h Φ).trans (h Ψ).symm⟩
  exact Module.finrank_zero_of_subsingleton

variable (k) [IsAlgClosed k] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- The twist selection rule is precisely commutation with the diagonal T-matrix. -/
theorem IsPremodular.twistMatrix_mul_torusMatrix (h : IsPremodular k θ)
    (S : SymmetricSeparability θ A) :
    twistMatrix k θ * torusMatrix k A = torusMatrix k A * twistMatrix k θ := by
  have := h.1
  have hend : ∀ x : SimpleClass C, Function.Bijective (algebraMap k (End x.rep)) :=
    fun x => AdmitsLocallyFinite.bijective_algebraMap_end k x.rep
  ext i j
  rw [twistMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ht : twistScalar k θ i.rep = twistScalar k θ j.rep
  · rw [ht, mul_comm]
  · have h0 := inductionMultiplicity_eq_zero_of_twist_ne h.2 S
      (twistScalar_smul_id k θ (hend i)).symm (twistScalar_smul_id k θ (hend j)).symm ht
    simp [torusMatrix, h0]

end CatLib.TensorCategory
