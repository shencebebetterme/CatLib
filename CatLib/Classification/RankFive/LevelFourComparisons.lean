/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:58:35 +08:00
-/
module

public import CatLib.Classification.RankFive.LevelFourRibbon
public import CatLib.TemperleyLieb.TiltingMonoidal
public import CatLib.Models.SlTwo.QuantumRibbon

/-!
# Unmarked comparison of the two level-four tensor models

The positive-loop Temperley–Lieb completion and the Racah category
exhaust the tensor realizations. For tilting quotients the parameter
determines the tensor category up to inversion. These statements concern
arbitrary linear tensor equivalences and do not prescribe the image of
the generating object.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory QuantumSL2 TemperleyLieb
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)

/-- Read the intrinsic loop directly from the generator in a Pieri presentation. -/
theorem loop_pieri {d : SchurGenerators ℂ (Weight 4) C} {V : C}
    (p : Pieri d V (by decide)) (a : ExactPairing V V) {δ : ℂ}
    (h : a.coevaluation' ≫ a.evaluation' = δ • 𝟙 (𝟙_ C)) :
    loop d.simpleClassEquiv p.categoryTable_eq = δ := by
  rw [loop_eq _ _ (p.one.some.symm ≪≫ (d.simpleClassRepIso 1).symm) a]
  exact (pairingTrace_eq_iff ℂ a a _).mpr h

theorem su2_iff : IsTensorEquivalent ℂ C (SU2 4) ↔ loop e he = -(Real.sqrt 3 : ℂ) := by
  let M := SU2.data 4
  exact (tensor_iff e he M.labels M.categoryTable_eq).trans
    (by rw [recoupling_loop])

theorem strand_loop : loopValue 4 = (Real.sqrt 3 : ℂ) := by
  norm_num [loopValue,Real.cos_pi_div_six]
  ring

private theorem signs_distinct : -(Real.sqrt 3 : ℂ) ≠ Real.sqrt 3 := by
  intro h
  have e := congrArg Complex.re h
  simp only [Complex.neg_re,Complex.ofReal_re] at e
  linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]

theorem temperleyLieb_iff : IsTensorEquivalent ℂ C (Completion 4) ↔
    loop e he = (Real.sqrt 3 : ℂ) := by
  let := completionFusionCategory (ℓ := 4) (by decide)
  have t := completionPieri (ℓ := 4) (by decide)
  exact (tensor_iff e he _ t.categoryTable_eq).trans
    (by rw [loop_pieri t (completionPairing 4) (completionPairing_loop 4),strand_loop])

include he in
/-- The two signs give a complete, disjoint list of concrete tensor models. -/
theorem concrete_dichotomy :
    Xor (IsTensorEquivalent ℂ C (SU2 4)) (IsTensorEquivalent ℂ C (Completion 4)) := by
  rw [Xor,su2_iff e he,temperleyLieb_iff e he]
  have m : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((loop_sq e he).trans m.symm) with h|h
  · simp [h,signs_distinct.symm]
  · simp [h,signs_distinct]

/-- Even a relabelling of the spinors cannot make the positive-loop
Temperley–Lieb completion tensor equivalent to the Racah category. -/
theorem temperleyLieb_ne_su2 : ¬ IsTensorEquivalent ℂ (SU2 4) (Completion 4) := by
  let M := SU2.data 4
  rw [temperleyLieb_iff M.labels M.categoryTable_eq,recoupling_loop]
  exact signs_distinct

variable {q r : ℂˣ} (hq : IsPrimitiveRoot ((q : ℂ)^2) (4+2))
    (hr : IsPrimitiveRoot ((r : ℂ)^2) (4+2))

theorem tilting_iff :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ C (Tilting.Quotient q) ↔ loop e he = -quantumInteger ℂ q 2 := by
  let := Weyl.tensorStable hq
  let := Weyl.fusionCategory hq (by decide)
  have t := Weyl.pieri hq (by decide)
  exact (tensor_iff e he _ t.categoryTable_eq).trans
    (by rw [loop_pieri t (Weyl.fundamentalPairing hq (by decide))
      (Weyl.fundamentalPairing_loop hq (by decide))])

/-- The tensor category remembers the parameter up to inversion. -/
theorem tilting_equivalence_iff :
    letI := Weyl.tensorStable hq
    letI := Weyl.tensorStable hr
    IsTensorEquivalent ℂ (Tilting.Quotient q) (Tilting.Quotient r) ↔ q = r ∨ q = r⁻¹ := by
  let := Weyl.tensorStable hq
  let := Weyl.tensorStable hr
  let := Weyl.fusionCategory hq (by decide)
  have t := Weyl.pieri hq (by decide)
  exact (tilting_iff _ t.categoryTable_eq hr).trans (by
    rw [loop_pieri t (Weyl.fundamentalPairing hq (by decide)) (Weyl.fundamentalPairing_loop hq
      (by decide)),neg_inj,Weyl.quantumInteger_two_eq_iff hq hr])

theorem su2_tilting_iff :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ (SU2 4) (Tilting.Quotient q) ↔
      q = Weyl.principal 4 ∨ q = (Weyl.principal 4)⁻¹ := by
  let M := SU2.data 4
  let := Weyl.tensorStable hq
  exact (tilting_iff M.labels M.categoryTable_eq hq).trans (by
    rw [recoupling_loop,neg_inj,← strand_loop,
      loopValue_eq_qint (Weyl.principal_primitive 4) (Weyl.principal_val 4),eq_comm,
      Weyl.quantumInteger_two_eq_iff hq (Weyl.principal_primitive 4)])

theorem temperleyLieb_tilting_iff :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ (Completion 4) (Tilting.Quotient q) ↔
      q = -Weyl.principal 4 ∨ q = (-Weyl.principal 4)⁻¹ := by
  let := completionFusionCategory (ℓ := 4) (by decide)
  let := Weyl.tensorStable hq
  have t := completionPieri (ℓ := 4) (by decide)
  exact (tilting_iff _ t.categoryTable_eq hq).trans (by
    rw [loop_pieri t (completionPairing 4) (completionPairing_loop 4),loopValue_neg_principal,
      neg_inj,eq_comm,Weyl.quantumInteger_two_eq_iff hq (neg_principal_primitive 4)])

variable [BraidedCategory C] (ribbon : RibbonStructure C)

/-- Recognition of the ordinary positive recoupling ribbon among the
eight possibilities. -/
theorem su2_ribbon_iff :
    IsRibbonEquivalent ℂ ribbon.θ standard.ribbon.θ ↔
      bracket e he ^ 2 = qPhase 4 1 ∧ ribbonSign e he ribbon = 1 := by
  exact (ribbon_iff e he standard.labels (rule standard.toRealization) ribbon standard.ribbon).trans
    (and_congr (by rw [← standard_parameter]; rfl)
      (by exact iff_of_eq (congrArg (fun z => ribbonSign e he ribbon = z)
        (congrArg Prod.snd standard_invariant))))

open scoped QuantumSL2.Weyl.Principal in
/-- The principal tilting quotient has the same recognition test for its
transported braiding and ribbon. -/
theorem principal_ribbon_iff :
    IsRibbonEquivalent ℂ ribbon.θ (Weyl.Principal.ribbon 4).θ ↔
      bracket e he ^ 2 = qPhase 4 1 ∧ ribbonSign e he ribbon = 1 := by
  have h : (Weyl.Principal.ribbon 4).EquivalentOver ℂ standard.ribbon :=
    (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ _ _).mpr
      (Weyl.Principal.ribbon_equivalent 4)
  rw [← su2_ribbon_iff,← RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ ribbon standard.ribbon,
    ← RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ ribbon (Weyl.Principal.ribbon 4)]
  exact ⟨fun a => a.trans h,fun a => a.trans h.symm⟩

end CatLib.SlTwo.LevelFour
