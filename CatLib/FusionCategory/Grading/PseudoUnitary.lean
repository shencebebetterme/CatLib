/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:23:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Support
public import CatLib.FusionCategory.Grading.IndexTwoEmbedding
public import CatLib.FusionCategory.Unitarity.Galois

/-! # Pseudo-unitarity of graded fusion categories

The entire category and its neutral component have proportional intrinsic
and Perron dimensions with the same positive integer factor. A single
Galois automorphism therefore tests pseudo-unitarity of both categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- For a tensor embedding of Frobenius–Perron index two, the target
has twice the intrinsic dimension of the source. The equality needs
no pivotal structures and allows vanishing intrinsic dimension. -/
theorem FusionImage.globalDim_of_index_two {k : Type*} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (index : fusionGlobalFPDim (C := C) k = 2 * fusionGlobalFPDim (C := D) k) :
    globalDim k C = 2 * globalDim k D := by
  let := SimpleClass.fintype k C
  obtain ⟨γ,f,e⟩ := FusionImage.index_two_grading (k := k) F ff index
  have t := γ.tensorEquivalent_neutral F ff fun X => by rw [e]
  have top : γ.support = ⊤ := top_unique fun g _ => (γ.mem_support_iff g).mpr (f g)
  rw [t.globalDim_eq,γ.globalDim_eq_card_support_mul,top]
  simp

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

namespace FusionGrading
variable {G : Type*} [Group G] [Fintype (SimpleClass C)] (γ : FusionGrading ℂ C G)

theorem pseudoUnitary_conjugate_iff_neutral (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     IsPseudoUnitary C) ↔
      IsPseudoUnitary ((⟨γ.Component 1⟩ : FusionModel ℂ).conjugate σ.toRingEquiv).carrier :=
  (pseudoUnitary_conjugate_iff_globalDim (C := C) σ).trans ((γ.conjugate_dimension_iff_neutral σ).trans
    (pseudoUnitary_conjugate_iff_globalDim (C := γ.Component 1) σ).symm)

theorem hasPseudoUnitaryConjugate_iff_neutral :
    HasPseudoUnitaryConjugate C ↔ HasPseudoUnitaryConjugate (γ.Component 1) :=
  exists_congr γ.pseudoUnitary_conjugate_iff_neutral

theorem pseudoUnitary_iff_of_neutral (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (ff : F.FullyFaithful) (image : ∀ X : C, F.essImage X ↔ γ.component ℂ C 1 X) :
    IsPseudoUnitary C ↔ IsPseudoUnitary D :=
  γ.pseudoUnitary_iff_neutral.trans (γ.tensorEquivalent_neutral F ff image).pseudoUnitary_iff.symm

end FusionGrading

/-- A fully faithful linear tensor functor of Frobenius–Perron index two
detects pseudo-unitarity of the ambient category. -/
theorem FusionImage.pseudoUnitary_iff_of_index_two (F : D ⥤ C)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (index : fusionGlobalFPDim (C := C) ℂ = 2 * fusionGlobalFPDim (C := D) ℂ) :
    IsPseudoUnitary C ↔ IsPseudoUnitary D := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨γ,_,eq⟩ := FusionImage.index_two_grading (k := ℂ) F ff index
  exact γ.pseudoUnitary_iff_of_neutral F ff fun X => by rw [eq]

end CatLib
