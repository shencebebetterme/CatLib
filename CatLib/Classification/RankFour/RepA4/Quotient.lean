/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:43:48 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Recognition
public import CatLib.FusionCategory.Pointed.Braided.RegularQuotient
import CatLib.FusionCategory.Pointed.Braided.MugerCentre.Properties
import CatLib.Modular.MugerNondegeneracy
import CatLib.TensorCategory.CentralizerFunctor

/-! # The two de-equivariantizations of the A₄ representation rule

Every embedding of the representations of the cyclic group of order
three is central and has image the pointed part. The modules over its
regular function algebra recover the Klein plane with the sign read off
from the exceptional twist, independently of the chosen embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed TensorCategory
open ClosedSimpleClasses FusionCenter Deequivariantization PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
local notation "T" => RankFour.Model.repA4.table

theorem plane_iff (b c : Bool) : IsBraidedEquivalent ℂ (Plane b) (Plane c) ↔ b = c := by
  rw [isBraidedEquivalent_iff_nonempty,
    PointedBraiding.braided_equivalent_iff_simple_isometry ℂ (lines b) (lines c)
      (q := fun a => if a = 1 then 1 else BoolSign.sign b)
      (q' := fun a => if a = 1 then 1 else BoolSign.sign c) (self b) (self c)]
  constructor
  · rintro ⟨f,h⟩
    have t := h Klein.x
    have n : Klein.x ≠ 1 := by decide +kernel
    exact spin_injective (by simpa [n] using t.symm)
  rintro rfl
  exact ⟨MulEquiv.refl _,fun _ => rfl⟩

theorem plane_nondegenerate_iff (b : Bool) : IsMugerNondegenerate (Plane b) ↔ b = true := by
  cases b
  · let := AdmitsFusion.ofExisting ℂ (Plane false)
    rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,
      (lines false).hasTrivialMugerCenter_iff_radical
        (q := fun a => if a = 1 then 1 else BoolSign.sign false) (self false)]
    refine ⟨fun h => ?_,by simp⟩
    have e := h Klein.x (fun _ => by simp [BoolSign.sign])
    exact False.elim ((by decide +kernel : Klein.x ≠ 1) e)
  · exact iff_of_true Label.threeFermion.nondegenerate rfl

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem center_eq_pointed_iff [Fintype (SimpleClass C)] (r : RibbonStructure C) :
    centralizerClasses ℂ (⊤ : ObjectProperty C) = invertibles ℂ C ↔
      twistScalar ℂ r (e 1) = -1 := by
  have t := sq_eq_one_iff.mp (twist_sq h r)
  constructor
  · intro eq
    apply t.resolve_left
    intro one
    have m := (near h).exceptional_transparent_iff.mpr ((symmetric_iff h r).mpr one)
    rw [eq] at m
    exact (invertible_iff h _).mp m rfl
  · intro neg
    refine le_antisymm (fun i hi => (invertible_iff h i).mpr ?_) (transparent h)
    rintro rfl
    have tr := (near h).exceptional_transparent_iff.mp hi
    have one := (symmetric_iff h r).mp tr
    norm_num [one] at neg

theorem unique_dimension_three [Fintype (SimpleClass C)] (S : ClosedSimpleClasses ℂ C)
    (d : S.fpDim = 3) : S = invertibles ℂ C := by
  exact IsometricAction.unique_subcategory Three (noninvertible_dimension h) prime (mass h) S
    (by rw [natCard_three,d]; norm_num)

theorem embedding :
    ∃ (F : FDRep ℂ Three ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (_ : F.Full) (_ : F.Faithful), (∀ V X, Centralizes X (F.obj V)) ∧
        F.essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  rw [← invertibles_property ℂ C]
  exact prime_embedding Three prime _ (transparent h) (pointed_tannakian h) (mass h)

variable (F : FDRep ℂ Three ⥤ C) [F.Additive] [F.Full] [F.Faithful]

section
variable [F.Monoidal]

theorem embedding_image : F.essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.embedding_image Three (noninvertible_dimension h) prime (mass h) F

theorem embedding_central : ∀ V X, Centralizes X (F.obj V) := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.embedding_central Three (noninvertible_dimension h)
    prime (mass h) (transparent h) F

end

variable [F.Braided] [F.Linear ℂ]

theorem regular_quotient_iff (r : RibbonStructure C) (b : Bool) :
    letI := braidedFusion F (embedding_central h F)
    IsBraidedEquivalent ℂ (Modules F) (Plane b) ↔ twistScalar ℂ r (e 1) = (BoolSign.sign b : ℂ) := by
  let := SimpleClass.fintype ℂ C
  let := braidedFusion F (embedding_central h F)
  obtain ⟨a,⟨E⟩,⟨L⟩⟩ := IsometricAction.regular_quotient triality
    (noninvertible_dimension h) prime (mass h) (transparent h) (quotient_mass h)
    (fun J _ _ => quotient_pointed h J) marks F
  have ht := (twist_map h (table a) r (triality a).ribbon L).trans (triplet_twist a)
  rw [ht,isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨B⟩
    have eq := (plane_iff a b).mp ((isBraidedEquivalent_iff_nonempty ..).mpr
      ⟨E.symm.trans B⟩)
    rw [eq]
  intro eq
  rw [← spin_injective (Units.ext eq)]
  exact ⟨E⟩

/-- The quotient is nondegenerate exactly in the nonsymmetric case. -/
theorem regular_nondegenerate_iff (r : RibbonStructure C) :
    letI := braidedFusion F (embedding_central h F)
    IsMugerNondegenerate (Modules F) ↔ twistScalar ℂ r (e 1) = -1 := by
  let := braidedFusion F (embedding_central h F)
  obtain ⟨b,_,t⟩ := model_parameter h r
  have eq := (regular_quotient_iff h F r b).mpr t
  rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,eq.hasTrivialMugerCenter_iff,
    hasTrivialMugerCenter_iff_isMugerNondegenerate,plane_nondegenerate_iff,t]
  cases b <;> norm_num [BoolSign.sign]

end CatLib.RankFour.RepA4
