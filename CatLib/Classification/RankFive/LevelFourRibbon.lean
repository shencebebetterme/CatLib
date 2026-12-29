/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:55:46 +08:00
-/
module

public import CatLib.Classification.RankFive.LevelFour
public import CatLib.Classification.Modular.PrimeModel
public import CatLib.Models.SlTwo.LevelFour.Ribbon
public import CatLib.Models.SlTwo.SignedRibbon

/-!
# The eight prime modular categories of the level-four fusion rule

Changing parity gives the two ribbon lifts of each braided class.
Their twist signs are visible in the spinor dimensions. Thus requiring
primality and modularity leaves the full list of ribbon classes intact.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionTable FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- No information or hypothesis is lost in forgetting that a realization of
this row of the low-rank prime modular catalog is prime modular. -/
def primeModels : PrimeModularRule.Model .suTwoFour ≃ RibbonModel where
  toFun P := P.toRibbonRealization
  invFun P := ⟨P,prime P.labels (rule P.toRealization) P.ribbon⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The primitive twelfth root and the independent parity sign. -/
def ribbonInvariant (P : RibbonModel) : ℂ × ℂ :=
  (braidedInvariant P.toBraidedRealization,ribbonSign P.labels (rule P.toRealization) P.ribbon)

/-- Both choices of ribbon on the same concrete recoupling category. -/
def signedModel (s : ℂ) (hs : s ^ 2 = 1) : RibbonModel :=
  .mk standard.toBraidedRealization ((SU2.data 4).signedRibbon s hs)

theorem signedModel_one : signedModel 1 (one_pow 2) = standard := by
  unfold signedModel
  rw [(SU2.data 4).signedRibbon_one]
  rfl

theorem signedModel_invariant (s : ℂ) (hs : s ^ 2 = 1) :
    ribbonInvariant (signedModel s hs) = (qPhase 4 1,s) := by
  refine Prod.ext standard_parameter ?_
  let M := SU2.data 4
  change twistScalar ℂ (M.signedRibbon s hs) (M.labels 1) /
    bracket M.labels M.categoryTable_eq ^ 3 = s
  have u : twist 4 1 = Racah.phase 4 2 ^ 3 := by
    rw [twist_def,Racah.phase,← Complex.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [M.signedTwistScalar,show (1 : Weight 4).val = 1 from rfl,pow_one,
    recoupling_bracket,← u]
  exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)

theorem standard_invariant : ribbonInvariant standard = (qPhase 4 1,1) := by
  rw [← signedModel_one,signedModel_invariant]

theorem ribbonInvariant_conjugate (P : RibbonModel) (σ : ℂ ≃+* ℂ) :
    ribbonInvariant (P.conjugate σ) = (σ (ribbonInvariant P).1, (ribbonInvariant P).2) :=
  Prod.ext (braidedInvariant_conjugate P.toBraidedRealization σ)
    (ribbonSign_conjugate P.labels (rule P.toRealization) P.ribbon σ)

theorem ribbon_classification : ClassifiedBy ribbonRel ribbonInvariant
    (fun z => IsPrimitiveRoot z.1 12 ∧ z.2 ^ 2 = 1) where
  exists_iff := by
    rintro ⟨a,s⟩
    constructor
    · rintro ⟨h,hs⟩
      obtain ⟨σ,e⟩ := (braided_classification.allowed standard.toBraidedRealization).exists_aut h
      refine ⟨(signedModel s hs).conjugate σ.toRingEquiv,?_⟩
      rw [ribbonInvariant_conjugate,signedModel_invariant,← standard_parameter]
      exact Prod.ext e rfl
    · rintro ⟨P,hP⟩
      rw [← hP]
      exact ⟨braided_classification.allowed P.toBraidedRealization,
        ribbonSign_sq P.labels (rule P.toRealization) P.ribbon⟩
  equiv_iff P Q := by
    rw [RibbonRealization.ribbonSetoid_iff,
      ribbon_iff P.labels (rule P.toRealization) Q.labels (rule Q.toRealization),
      ribbonInvariant,ribbonInvariant,Prod.mk.injEq]
    rfl

/-- All fibers over the braided classes are precisely the two signs. -/
def ribbonClassesEquiv :
    Quotient ribbonRel ≃ Quotient braidedRel × {s : ℂ // s ^ 2 = 1} :=
  ribbon_classification.classesEquiv.trans
    ((Equiv.subtypeProdEquivProd (p := fun a : ℂ => IsPrimitiveRoot a 12)
      (q := fun s : ℂ => s ^ 2 = 1)).trans
      (Equiv.prodCongr braided_classification.classesEquiv.symm (Equiv.refl _)))

@[simp] theorem ribbonClassesEquiv_mk (P : RibbonModel) :
    ribbonClassesEquiv (Quotient.mk _ P) =
      (Quotient.mk _ P.toBraidedRealization,
        ⟨(ribbonInvariant P).2,ribbonSign_sq P.labels (rule P.toRealization) P.ribbon⟩) := by
  apply Prod.ext
  · exact braided_classification.classesEquiv.symm_apply_apply
      (Quotient.mk braidedRel P.toBraidedRealization)
  · rfl

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 8 := by
  rw [Nat.card_congr ribbonClassesEquiv,Nat.card_prod,card_braided,
    Complex.natCard_pow_eq 2 (by norm_num)]

end CatLib.SlTwo.LevelFour
