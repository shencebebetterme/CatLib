module

public import CatLib.TensorCategory.Unitary.StandardDuality
public import CatLib.TensorCategory.TensorStructure

/-! # Standard solutions on simple objects of a unitary fusion category

The squared length of a nonzero map from the tensor unit is a positive real:
positivity factors its endomorphism square through an endomorphism of the
simple unit, and the C*-identity detects its vanishing. A positive rescaling
balances the two nonzero lengths in an exact pairing.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

/-- The squared length of a nonzero map from the unit is a strictly positive
real scalar acting on the unit. -/
theorem UnitaryFusionCategory.positive_length_sq {V : C} (f : 𝟙_ C ⟶ V) (hf : f ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ f ≫ dagger f = (a : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨g, hg⟩ := CStarCategory.comp_dagger_positive f
  let z := (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (End.of g)
  have hz : z • 𝟙 (𝟙_ C) = g := congrArg End.asHom
    ((TensorCategory.unitEndEquiv (k := ℂ) (C := C)).apply_symm_apply (End.of g))
  have sq : f ≫ dagger f = (Complex.normSq z : ℂ) • 𝟙 (𝟙_ C) := by
    rw [hg, ← hz, CStarCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, smul_smul]
    exact congrArg (fun c : ℂ => c • 𝟙 (𝟙_ C)) (Complex.mul_conj z)
  refine ⟨_, Complex.normSq_pos.mpr ?_, sq⟩
  intro hz0
  have hzero : f ≫ dagger f = 0 := by simpa [hz0] using sq
  let : Norm (𝟙_ C ⟶ 𝟙_ C) := CStarCategory.homNorm _ _
  let : Norm (𝟙_ C ⟶ V) := CStarCategory.homNorm _ _
  have normZero := ((CStarCategory.normCore (𝟙_ C) (𝟙_ C)).norm_eq_zero_iff (0 : 𝟙_ C ⟶ 𝟙_ C)).mpr rfl
  have h := (CStarCategory.norm_comp_dagger f).symm
  rw [hzero, normZero] at h
  exact hf (((CStarCategory.normCore (𝟙_ C) V).norm_eq_zero_iff f).mp (sq_eq_zero_iff.mp h))

namespace DualitySolution
variable {X Y : C} (p : ExactPairing X Y)

/-- Any exact pairing on a simple object admits a standard solution obtained
by scaling the given cup by a positive real and the given cap by its inverse. -/
theorem exists_positive_standard_rescaling [Simple X] :
    ∃ (t : ℝ) (ht : 0 < t),
      IsStandard (rescale p (Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne'))) := by
  obtain ⟨hcup, hcap⟩ : p.coevaluation' ≠ 0 ∧ p.evaluation' ≠ 0 :=
    @exactPairing_maps_ne_zero C _ _ _ _ X Y p (id_nonzero X)
  have hcap' : dagger p.evaluation' ≠ 0 := by
    intro h
    apply hcap
    have zero : dagger (0 : 𝟙_ C ⟶ Y ⊗ X) = 0 := by
      simpa only [zero_smul, star_zero] using (CStarCategory.dagger_smul (0 : ℂ) (0 : 𝟙_ C ⟶ Y ⊗ X))
    simpa only [DaggerCategory.dagger_dagger, zero] using congrArg dagger h
  obtain ⟨a, ha, hA⟩ := UnitaryFusionCategory.positive_length_sq p.coevaluation' hcup
  obtain ⟨b, hb, hB⟩ := UnitaryFusionCategory.positive_length_sq (dagger p.evaluation') hcap'
  have A : cupClosure p (𝟙 X) = (a : ℂ) • 𝟙 (𝟙_ C) := by simpa [cupClosure] using hA
  have B : capClosure p (𝟙 X) = (b : ℂ) • 𝟙 (𝟙_ C) := by simpa [capClosure] using hB
  have hab : 0 < a * b := mul_pos ha hb
  let d := Real.sqrt (a * b)
  have hd : 0 < d := Real.sqrt_pos.mpr hab
  exact ⟨Real.sqrt (d / a), Real.sqrt_pos.mpr (div_pos hd ha),
    (standard_rescale_of_closures p a b d ha hd (Real.sq_sqrt hab.le).symm A B).1⟩

/-- Every simple object of a unitary fusion category has a standard pairing
with its chosen right dual. -/
theorem exists_standard (X : C) [Simple X] :
    ∃ p : ExactPairing X (Xᘁ : C), IsStandard p := by
  let p : ExactPairing X (Xᘁ : C) := inferInstance
  obtain ⟨t, ht, h⟩ := exists_positive_standard_rescaling p
  exact ⟨_, h⟩

end DualitySolution
end CatLib
