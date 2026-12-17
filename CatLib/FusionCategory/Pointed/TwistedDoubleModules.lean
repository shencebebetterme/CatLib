/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:12:06 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupTheoreticalModules
public import CatLib.FusionCategory.Pointed.EnvelopingProduct

/-! # Module categories over twisted Drinfeld doubles -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalOpposite SemisimpleModuleModel DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
  FusionCategory.reverseTensor FusionCategory.center FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω)

/-- The subgroup obstruction in Theorem 3.2 is the vanishing of the
restriction of the difference of the two pullbacks in third cohomology. -/
theorem double_admissible (H : Subgroup (G × G)) :
    (∃ ψ : H → H → kˣ, IsSubgroupAlgebraCochain (envelopingCocycle ω) H ψ) ↔
      (h.enveloping.comap H.subtype).cohomologyClass = 0 :=
  exists_subgroupAlgebraCochain_iff h.enveloping H

variable [Finite G] [IsAlgClosed k] [CharZero k]

/-- Ostrik, Theorem 3.2. The indecomposable module categories over
Z(Vec_G^ω) are parametrized by twisted conjugacy classes of subgroups
of G × G equipped with trivializations of p₁*ω / p₂*ω. -/
def doubleModuleParameters :
    Quotient (SubgroupDatum.conjugacy h.enveloping) ≃ Classes k (Center (TwistedGradedVec ω h)) := by
  apply Classical.choice
  obtain ⟨E,lin,⟨mon⟩,_⟩ := enveloping_equivalence h
  exact ⟨((SubgroupDatum.classification h.enveloping).trans (restrictEquiv k E).symm).trans
    (moduleClassesCenter k (TwistedGradedVec ω h)).symm⟩

end CatLib.TwistedGradedVec
