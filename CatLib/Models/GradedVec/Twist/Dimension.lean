/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:05:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.Models.GradedVec.LineVectors
public import CatLib.Models.GradedVec.TwistedFusion

/-! # Dimensions in pointed fusion categories

For an invertible simple X, evaluation exhibits Xᘁ ⊗ X ≅ 𝟙. In the graded
model, the multiplicity space Hom(k_g,V) identifies linearly with V_g.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
universe u

namespace TwistedGradedVec
open GradedVec
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω)

/-- The degree numbering g ↦ [k_g] for the cocycle-twisted category. -/
def degreeClasses : G ≃ SimpleClass (TwistedGradedVec ω h) := simpleClassEquiv k

/-- The simple multiplicity for [k_g] is dim V_g, for the chosen representative
of the simple class as well as for the standard line. -/
theorem degree_multiplicity (V : TwistedGradedVec ω h) (g : G) :
    Module.finrank k ((degreeClasses h g).rep ⟶ V) = Module.finrank k (V.obj.obj ⟨g⟩) :=
  ((Linear.homCongr k (SimpleClass.repOfIso (line k g)) (Iso.refl (show GradedVec k G from V))).trans
    (fromLineLinearEquiv V g)).finrank_eq

variable [Fintype G] [IsAlgClosed k]

/-- The FP dimension of V in Vec_G^ω is its total vector-space dimension ∑_g dim V_g. -/
theorem fpDim_eq_sum (V : TwistedGradedVec ω h) :
    fusionFPDim k V = ∑ g : G, (Module.finrank k (V.obj.obj ⟨g⟩) : ℝ) := by
  let := Fintype.ofEquiv G (degreeClasses h)
  rw [fusionFPDim_sum_simples, ← (degreeClasses h).sum_comp]
  apply Finset.sum_congr rfl
  intro g _
  rw [degree_multiplicity, fusionFPDim_rep_of_invertible k _ (pointed ω h _ inferInstance), mul_one]

/-- The global dimension of the pointed model is FPdim(Vec_G^ω) = |G|. -/
theorem globalFPDim : fusionGlobalFPDim (C := TwistedGradedVec ω h) k = Fintype.card G := by
  rw [fusionGlobalFPDim_numbering k (degreeClasses h)]
  have dim (i : SimpleClass (TwistedGradedVec ω h)) :=
    fusionFPDim_rep_of_invertible k i (pointed ω h _ inferInstance)
  simp [dim]

end TwistedGradedVec
end CatLib
