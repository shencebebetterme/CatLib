/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:21:17 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCanonical

/-! # A normalization counterexample on the tensor unit

Replace the algebra unit by twice the identity and multiplication by
half the unitor. The dagger Frobenius equations and commutativity of
endomorphisms still hold. The Jones element is four times the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open MonoidalPreadditive MonoidalLinear UnitaryMonoidalCategory
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
local notation "U" => 𝟙_ C

@[instance_reducible] def scaledUnit (r : ℂ) (p : r ≠ 0) : MonObj (𝟙_ C) where
  one := r • 𝟙 _
  mul := r⁻¹ • (λ_ U).hom
  one_mul := by
    rw [smul_whiskerRight,id_whiskerRight,Linear.smul_comp,id_comp,smul_inv_smul₀ p]
  mul_one := by
    rw [whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,id_comp,smul_inv_smul₀ p]
    monoidal
  mul_assoc := by
    rw [smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,
      Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,Linear.comp_smul]
    congr 2
    monoidal

variable [CStarCategory C] [UnitaryMonoidalCategory C]
theorem scaled_frobenius (r : ℂ) (p : r ≠ 0) : letI := scaledUnit C r p
    IsBimoduleComultiplication (dagger μ[𝟙_ C]) := by
  let := scaledUnit C r p
  have m : μ[𝟙_ C] = r⁻¹ • (λ_ U).hom := rfl
  unfold IsBimoduleComultiplication
  rw [m,dagger_smul,show dagger (λ_ U).hom = _ from leftUnitor_unitary _]
  simp only [whiskerLeft_smul,smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  constructor <;> rw [smul_comm] <;> congr 2 <;> monoidal

omit [UnitaryMonoidalCategory C] in
theorem scaled_mass (s : ScalarUnit C) (r : ℂ) (p : r ≠ 0) :
    letI := scaledUnit C r p
    mass s (𝟙_ C) = r * star r := by
  let := scaledUnit C r p
  rw [mass,show η[𝟙_ C] = r • 𝟙 U from rfl,dagger_smul,DaggerCategory.dagger_id,
    Linear.smul_comp,id_comp,smul_smul,scalar_id]

omit [UnitaryMonoidalCategory C] [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem commuting_unit (s : ScalarUnit C) : Commuting (𝟙_ C) := by
  intro x y
  rw [← scalar_eq s x,Linear.smul_comp,id_comp,Linear.comp_smul,comp_id]

theorem scaled_canonical_iff (s : ScalarUnit C) (r : ℂ) (p : r ≠ 0) :
    letI := scaledUnit C r p
    IsCanonical s (scaled_frobenius C r p) ↔ r * star r = 1 := by
  let := scaledUnit C r p
  let : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C) :=
    Module.Finite.of_surjective (scalar s).symm.toLinearMap (scalar s).symm.surjective
  rw [canonical_iff s (scaled_frobenius C r p) (commuting_unit C s),
    ← (scalar s).injective.eq_iff,← show mass s (𝟙_ C) = _ from scaled_mass C s r p]
  have e := scalar_id s 1
  rw [one_smul] at e
  rw [e]
  rfl

theorem scaled_counterexample (s : ScalarUnit C) :
    ∃ (_ : MonObj (𝟙_ C)) (f : IsBimoduleComultiplication (dagger μ[𝟙_ C])),
      Commuting (𝟙_ C) ∧ η[𝟙_ C] ≠ 0 ∧ convolutionUnit (𝟙_ C) = (4 : ℂ) • 𝟙 (𝟙_ C) ∧
      ¬ IsCanonical s f := by
  let := scaledUnit C 2 (by norm_num)
  refine ⟨scaledUnit C 2 (by norm_num),scaled_frobenius C 2 (by norm_num),
    commuting_unit C s,?_,?_,?_⟩
  · exact smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (id_unit s)
  · rw [convolutionUnit,show η[𝟙_ C] = (2 : ℂ) • 𝟙 U from rfl,dagger_smul,
      DaggerCategory.dagger_id,Linear.smul_comp,id_comp,smul_smul]
    norm_num
  rw [scaled_canonical_iff]
  norm_num

end CatLib.QuantumSchur
