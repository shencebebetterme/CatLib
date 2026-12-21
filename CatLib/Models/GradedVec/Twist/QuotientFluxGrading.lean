/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:04:09 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.FluxSubcategory
public import CatLib.Models.GradedVec.Twist.Solvable
public import CatLib.FusionCategory.Grading.RepresentationCentralizer

/-! # The quotient grading and the centralizer of quotient representations -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center braidedFusionCenter
set_option maxHeartbeats 850000
variable {G k : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)
set_option backward.isDefEq.respectTransparency false

variable [Fintype (SimpleClass (TwistedGradedVec ω h))] (H : Subgroup G) [H.Normal]

/-- Coarsen the line grading of the twisted pointed category by a normal subgroup. -/
def quotientLines : FusionGrading k T (G ⧸ H) where
  degree i := QuotientGroup.mk' H ((lineGrading h).degree i)
  mul_degree i j l nz := by rw [(lineGrading h).mul_degree i j l nz,map_mul]

theorem quotientLines_faithful : (quotientLines h H).IsFaithful :=
  (QuotientGroup.mk'_surjective H).comp (degreeClasses h).symm.surjective

omit [IsAlgClosed k] [Fintype G] [Fintype (SimpleClass (TwistedGradedVec ω h))] in
theorem hasFlux_iff_map (X : Z) (a : G) :
    HasFlux X a ↔ ∃ f : (degreeClasses h a).rep ⟶ X.1, f ≠ 0 := by
  let e : ((degreeClasses h a).rep ⟶ X.1) ≃ₗ[k] X.1.obj.obj ⟨a⟩ :=
    (Linear.homCongr k (SimpleClass.repOfIso (line k a))
      (Iso.refl (show GradedVec k G from X.1))).trans (fromLineLinearEquiv X.1 a)
  exact e.toEquiv.nontrivial_congr.symm.trans (nontrivial_iff_exists_ne 0)

theorem quotientLines_neutral (X : Z) :
    (quotientLines h H).component k T 1 X.1 ↔ (fluxTriple n H).objects h X := by
  rw [fluxTriple_iff]
  have eq (a : G) : (quotientLines h H).degree (degreeClasses h a) = 1 ↔ a ∈ H := by
    change QuotientGroup.mk' H ((degreeClasses h).symm (degreeClasses h a)) = 1 ↔ _
    rw [Equiv.symm_apply_apply]
    exact QuotientGroup.eq_one_iff _
  constructor
  · exact fun hx a f => (eq a).mp (hx _ ((hasFlux_iff_map h X a).mp f))
  · intro hx i f
    obtain ⟨a,rfl⟩ := (degreeClasses h).surjective i
    exact (eq a).mpr (hx a ((hasFlux_iff_map h X a).mpr f))

theorem centralizes_quotient (X : Z) :
    (∀ V, Centralizes ((quotientLines h H).representationFunctor.obj V) X) ↔
      (fluxTriple n H).objects h X :=
  ((quotientLines h H).centralizes_all_representations_iff X).trans
    (quotientLines_neutral h n H X)
end CatLib.DoubleTriple
