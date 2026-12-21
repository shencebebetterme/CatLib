/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:05:07 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.QuotientFluxGrading
public import CatLib.FusionCategory.EssentialImage
public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension

/-! # The canonical intersection as a copy of quotient representations -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center braidedFusionCenter
set_option maxHeartbeats 850000
variable {G k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)
set_option backward.isDefEq.respectTransparency false

variable [Fintype (SimpleClass (TwistedGradedVec ω h))] (H : Subgroup G) [H.Normal]

/-- The canonical embedding for the quotient grading has exactly the
objects supported at 1 on which H acts trivially. -/
theorem quotient_image (X : Z) :
    (quotientLines h H).representationFunctor.essImage X ↔
      (fluxTriple n H).swap.objects h X := by
  let γ := quotientLines h H
  let F := γ.representationFunctor
  let j := γ.representationFullyFaithful (quotientLines_faithful h H)
  let := FiniteGroupRepresentations.symmetricFusionStructure k (G ⧸ H)
  obtain ⟨Q,hQ⟩ := (centerSubcategoryClassification h n).surjective (FusionImage.classes k F j)
  change Q.subcategory h = FusionImage.classes k F j at hQ
  have im (Y : Z) : Q.objects h Y ↔ F.essImage Y := by
    rw [← Q.subcategory_property h n,hQ,FusionImage.property]
  have sw : Q.swap = fluxTriple n H := by
    apply eq_of_objects_eq h n
    rw [← Q.centralizer_objects h n]
    funext Y
    apply propext
    rw [← centralizes_quotient h n H Y]
    constructor
    · exact fun hy V => (hy _ ((im _).mpr (F.obj_mem_essImage V))).symm
    · intro hy W hw
      obtain ⟨V,⟨i⟩⟩ := (im W).mp hw
      exact (hy V).symm.of_mono_right i.inv
  rw [← sw,swap_swap]
  exact (im X).symm

/-- Naidu–Nikshych, p. 2, with arbitrary triples in the second slot. -/
theorem intersection_image (P : DoubleTriple ω) (X : Z) :
    letI := P.normalH
    (quotientLines h P.H).representationFunctor.essImage X ↔
      ((fluxTriple n (⊥ : Subgroup G)).subcategory h).property X ∧
        (P.subcategory h).property X := by
  let := P.normalH
  rw [quotient_image h n,subcategory_property h n,subcategory_property h n,intersection_iff]
end CatLib.DoubleTriple
