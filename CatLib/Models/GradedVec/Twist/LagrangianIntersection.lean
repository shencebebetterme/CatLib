/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:05:55 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.QuotientRepresentations
public import CatLib.Models.GradedVec.Twist.DoubleLagrangianSubcategories

/-! # The intersection with the canonical Lagrangian in a twisted quantum double -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center braidedFusionCenter
set_option maxHeartbeats 850000
variable {G k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
set_option backward.isDefEq.respectTransparency false

attribute [local instance] repBraidedFusion
open DoubleTriple

/-- The canonical Lagrangian L(1,1) in the right-module presentation. -/
def canonicalLagrangian : ClosedSimpleClasses k (Rep h n) :=
  subcategoryClassification h n (fluxTriple n ⊥)

theorem canonical_isLagrangian : IsLagrangian h n (canonicalLagrangian h n) := by
  apply (isLagrangian_iff h n _).mpr
  constructor
  · apply DoubleTriple.ext <;> simp [swap,fluxTriple]
  · intros; rfl

/-- Naidu–Nikshych, introduction. For any triple P, the intersection
with L(1,1) is the essential image of a fully faithful braided linear
tensor functor from Rep(G/P.H). For a Lagrangian P the two subgroups agree. -/
theorem canonical_intersection (P : DoubleTriple ω) :
    letI := P.normalH
    ∃ (F : FDRep k (G ⧸ P.H) ⥤ Rep h n) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (_ : F.Full) (_ : F.Faithful), ∀ X,
      (canonicalLagrangian h n ⊓ subcategoryClassification h n P).property X ↔ F.essImage X := by
  let := P.normalH
  let := SimpleClass.fintype k (TwistedGradedVec ω h)
  let γ := quotientLines h P.H
  let J := γ.representationFunctor
  let j := γ.representationFullyFaithful (quotientLines_faithful h P.H)
  let : J.Full := j.full
  let : J.Faithful := j.faithful
  let E := braidedCenterEquivalence h n
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨J ⋙ E.functor,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro X
  rw [ClosedSimpleClasses.property_inf]
  change (subcategoryClassification h n (fluxTriple n ⊥)).property X ∧
    (subcategoryClassification h n P).property X ↔ _
  rw [subcategoryClassification_iff,subcategoryClassification_iff,
    ← subcategory_property h n,← subcategory_property h n,← intersection_image h n]
  constructor
  · rintro ⟨V,⟨e⟩⟩
    exact ⟨V,⟨E.functor.mapIso e ≪≫ E.counitIso.app X⟩⟩
  · rintro ⟨V,⟨e⟩⟩
    exact ⟨V,⟨E.unitIso.app (J.obj V) ≪≫ E.inverse.mapIso e⟩⟩
end CatLib.TwistedDouble
