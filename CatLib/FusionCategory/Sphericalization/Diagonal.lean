/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:22:19 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignRecovery
public import CatLib.FusionCategory.Sphericalization.MarkedProduct
public import CatLib.FusionCategory.Sphericalization.GradingQuotient
public import CatLib.FusionCategory.Sphericalization.PivotalHeight

/-! # Diagonal condensation and its marked grading group

Identify the negative unit of the balanced cover with a prescribed
central line of order dividing two. The sphericalization of the
resulting module category recovers the entire Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {Γ : Type} [Group Γ] {c : Γ}

namespace MarkedProduct
variable (D : MarkedProduct C Γ c)

/-- Right modules over the regular algebra of the diagonal central sign. -/
abbrev quotient := SignQuotient.Modules D.p D.b D.square D.self D.dim

/-- The free module functor induces the inverse of this group isomorphism. -/
def grading : markedGroup D.quotient ≃* markedGroup C × Γ :=
  (SignQuotient.recoveryGrading D.p D.b D.square D.self D.dim D.spherical).trans D.e

theorem grading_sign : D.grading (signDegree D.quotient) = (signDegree C, c) := by
  rw [grading, MulEquiv.trans_apply, SignQuotient.recoveryGrading_mark _ _ _ _ _ _ D.label D.repIso]
  exact D.mark

theorem rank : Nat.card (SimpleClass D.quotient) = Nat.card Γ * Nat.card (SimpleClass C) := by
  have h := SignQuotient.rank D.p D.b D.square D.self D.dim
  rw [D.card, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm

theorem height : pivotalHeight D.quotient =
    min (pivotalHeight C) (twoHeight (Abelianization.of c)) := by
  change twoHeight (Abelianization.of (signDegree D.quotient)) = _
  rw [← twoHeight_of_map D.grading, D.grading_sign, twoHeight_of_prod]
  rfl

/-- With no ordinary grading or pivot on the input, the prescribed group
is the whole marked group of the output. -/
def gradingOfTrivial [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hn : ¬ AdmitsPivotalStructure C) : markedGroup D.quotient ≃* Γ :=
  letI := markedGroup_subsingleton C (by
    by_contra h
    exact hn ((pivotal_iff_signDegree C).mpr h))
  letI : Unique (markedGroup C) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  D.grading.trans MulEquiv.uniqueProd

theorem gradingOfTrivial_sign [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hn : ¬ AdmitsPivotalStructure C) :
    D.gradingOfTrivial hn (signDegree D.quotient) = c :=
  congrArg Prod.snd D.grading_sign

/-- The ordinary group is the quotient by the distinguished cyclic subgroup. -/
def ordinaryOfTrivial [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hn : ¬ AdmitsPivotalStructure C) [(Subgroup.zpowers c).Normal] :
    semisimpleUniversalGradingGroup ℂ D.quotient ≃* Γ ⧸ Subgroup.zpowers c := by
  exact gradingEquivOfSurjection D.quotient (D.gradingOfTrivial hn)
    (QuotientGroup.mk' (Subgroup.zpowers c)) (QuotientGroup.mk'_surjective _)
    (by rw [D.gradingOfTrivial_sign hn, QuotientGroup.ker_mk'])

end MarkedProduct

/-- The diagonal condensation `C_F(Γ,c)`, for any central element of square one. -/
abbrev diagonal (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (Γ : Type) [Group Γ] [Finite Γ] (c : Γ) (hc : c ^ 2 = 1) (cent : ∀ g, Commute c g) :=
  (markedProduct C Γ c hc cent).quotient

end CatLib.BalancedCover
