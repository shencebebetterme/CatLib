/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:12 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenClassification
public import CatLib.Modular.Transitive.EvenProfile
import CatLib.FusionCategory.Frobenius.ModularPullback

/-! # The unique ribbon on any braided odd-level adjoint realization

The algebraic fusion rule forces nondegeneracy and primeness. The ribbon
exists by transport and is unique. The profile records all dimensions,
twists and Hopf links with one compatible Galois automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory FusionCenter Transitive SU2
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ}

namespace SU2

private theorem standard_nondegenerate (odd : ℓ % 2 = 1) :
    IsMugerNondegenerate (evenStandard ℓ).C := by
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart ℓ)
  exact (evenRibbon ℓ).isMugerNondegenerate_of_isModular ℂ (even_modular odd)

private theorem model_nondegenerate (Q : FusionTable.RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ))
    (h : IsMugerNondegenerate Q.C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsMugerNondegenerate (Q.conjugate σ.toRingEquiv).C :=
  h

theorem evenModel_nondegenerate (σ : ℂ ≃ₐ[ℚ] ℂ) (odd : ℓ % 2 = 1) :
    IsMugerNondegenerate (evenModel ℓ σ).C :=
  model_nondegenerate (evenStandard ℓ) (standard_nondegenerate odd) σ

end SU2

section Braided

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ)
include odd pos h

theorem even_nondegenerate : IsMugerNondegenerate C := by
  obtain ⟨σ,q⟩ := even_braided_model odd pos e h
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C _).mp q
  exact Frobenius.nondegenerate_pullback ℂ E (evenModel_nondegenerate σ odd)

theorem even_isPrimeModular (r : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    r.IsPrimeModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ⟨r.isModular_of_isMugerNondegenerate ℂ (even_nondegenerate odd pos e h),
    fun S _ => even_closed odd e h S⟩

/-- Every braiding extends uniquely to a ribbon, which is prime modular. -/
theorem even_unique_ribbon :
    letI := BraidedFusionCategory.ofExisting ℂ C
    ∃! r : RibbonStructure C, r.IsPrimeModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := even_unique_pivot odd e h
  obtain ⟨σ,q⟩ := even_braided_model odd pos e h
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C _).mp q
  exact ⟨(evenModel ℓ σ).ribbon.pullback E.functor,even_isPrimeModular odd pos e h _,
    fun _ _ => (RibbonStructure.subsingleton_of_unique_pivot C).elim _ _⟩

end Braided

/-- The usual transitive-category formulas apply at every odd level,
including those for which the conductor is composite. -/
theorem even_profile {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ) (r : RibbonStructure C) :
    ∃ z : ℂ, ∃ P : Profile r ℓ z, P.label = e := by
  obtain ⟨σ,d,t⟩ := even_scalar_data odd pos e h r
  exact ⟨σ (phase ℓ^2),⟨e,((evenTable_laws ℓ).simple_labels ℂ e h).1,h,σ,rfl,d,t⟩,rfl⟩

end CatLib.SlTwo
