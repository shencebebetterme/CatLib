/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:01:15 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Neutral
public import CatLib.Models.WZW.Metaplectic.Spin
public import CatLib.Models.WZW.A1Verlinde
public import CatLib.Models.WZW.WittGeneration.LevelTwo
public import CatLib.Models.SlTwo.Four
public import CatLib.FusionCategory.Grading.CategoricalBurnside
public import CatLib.FusionCategory.Braid.FiniteMultiplicity

/-! # Metaplectic anyons in the odd orthogonal quantum model

The rank-one endpoint is A₁ at level four. The other ranks have
type B at level two. We identify all simple objects and prove finite
braid image for **every** object. Applying the multiplicity-space
criterion to either spin gives the obstruction to universality on
any invariant subspace.

See Rowell and Wenzl, *SO(N)₂ braid group representations are Gaussian*.
The statement follows quantum-topology 4934c65, R1096,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory MonoidalCategory DynkinType ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

/-- Type of the SO(2n+1)₂ theory, with the rank-one normalization. -/
def oddType {n : ℕ} (hn : 1 ≤ n) : DynkinType :=
  if h : n = 1 then .A 1 else .B n (by omega)

def oddLevel (n : ℕ) : ℕ := if n = 1 then 4 else 2

private theorem square_of_charge {t : DynkinType} {k : ℕ} (x : Weight t k)
    (one : x.qdim = 1) (dual : t.charge k x = x) :
    let i := (quantumModel t k).labels x
    Nonempty (i.rep ⊗ i.rep ≅ 𝟙_ (W t k)) := by
  let i := (quantumModel t k).labels x
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ i (by
    rw [quantumModel_fpDim,one,one_pow])
  have e : fusionDualClass ℂ i = i := (quantumModel_labels_charge t k x).symm.trans
    (congrArg (quantumModel t k).labels dual)
  let := (inv.pairing_isIso (i.repᘁ : W t k)).2
  let u := eqToIso (congrArg SimpleClass.rep e.symm) ≪≫ fusionDualClassRepIso ℂ i
  exact ⟨whiskerLeftIso i.rep u ≪≫ (asIso (η_ i.rep (i.repᘁ : W t k))).symm⟩

private def rankOneLabels : ((Fin 2 ⊕ Fin 1) ⊕ Fin 2) ≃ Fin 5 :=
  Equiv.ofBijective (Sum.elim (Sum.elim ![0,4] (fun _ => 2)) ![1,3]) (by decide)

private theorem odd_big {n : ℕ} (hn : 1 ≤ n) (h : n ≠ 1) :
    oddType hn = .B n (by omega) ∧ oddLevel n = 2 :=
  ⟨dite_eq_right h,ite_eq_right h⟩

/-- Both the rank-one and higher-rank quantum models have finite braid
images. The proof uses categorical Burnside at dimension twelve. -/
theorem odd_propertyF {n : ℕ} (hn : 1 ≤ n) : PropertyF (W (oddType hn) (oddLevel n)) := by
  by_cases h : n = 1
  · subst n
    change PropertyF (W (.A 1) 4)
    apply IsWeaklyGroupTheoreticalFusion.propertyF (k := ℂ)
    apply weaklyGroupTheoretical_of_solvable ℂ
    apply solvable_of_two_prime_dimension (a := 2) (b := 1) Nat.prime_two Nat.prime_three
    rw [Generation.global_one,SlTwo.SU2.Four.total]
    norm_num
  rw [(odd_big hn h).1,(odd_big hn h).2]
  exact TypeB.LevelTwo.propertyF (by omega)

/-- A complete simple labelling. The two leftmost labels are the
tensor unit and the order-two line, the middle labels are the
dimension-two objects, and the two rightmost labels are the anyons. -/
theorem odd_labels {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ((Fin 2 ⊕ Fin n) ⊕ Fin 2) ≃ SimpleClass (W (oddType hn) (oddLevel n)),
      L (.inl (.inl 0)) = fusionUnitClass ℂ ∧
      Nonempty ((L (.inl (.inl 1))).rep ⊗ (L (.inl (.inl 1))).rep ≅ 𝟙_ _) ∧
      (∀ j, fusionFPDim ℂ (L (.inl (.inr j))).rep = 2) ∧
      (∀ x, fusionFPDim ℂ (L (.inr x)).rep = Real.sqrt (2*n+1 : ℝ)) := by
  by_cases h : n = 1
  · subst n
    rw [show oddType hn = .A 1 by rfl,show oddLevel 1 = 4 by rfl]
    let f := (Weight.equivA1 4).symm
    let m := quantumModel (.A 1) 4
    refine ⟨rankOneLabels.trans (f.trans m.labels),?_,?_,?_,?_⟩
    · change m.labels (f 0) = _
      have hz : f 0 = Weight.vacuum (.A 1) 4 := by rfl
      rw [hz]
      exact quantumModel_labels_vacuum _ _
    · apply square_of_charge (f 4)
      · rw [Weight.qdim_A1]
        exact SlTwo.qdim_boson 1
      have u := verlinde_unit (.A 1) 4 (f 4) (f 4)
      rw [A1Step.verlinde] at u
      split at u
      · assumption
      change (SlTwo.fusion 4 4 4 0 : ℂ) = 0 at u
      simp [SlTwo.fusion_zero_out] at u
    · intro j
      change fusionFPDim ℂ (m.labels (f 2)).rep = 2
      rw [quantumModel_fpDim,Weight.qdim_A1]
      exact SlTwo.SU2.Four.middle
    · intro x
      change fusionFPDim ℂ (m.labels (f (rankOneLabels (.inr x)))).rep = _
      rw [quantumModel_fpDim,Weight.qdim_A1]
      norm_num
      fin_cases x
      · exact SlTwo.SU2.Four.fundamental
      exact (SlTwo.qdim_reflect 4 1).trans SlTwo.SU2.Four.fundamental
  have p : 2 ≤ n := by omega
  rw [(odd_big hn h).1,(odd_big hn h).2]
  let m := quantumModel (.B n p) 2
  refine ⟨TypeB.LevelTwo.labels p,?_,?_,?_,?_⟩
  · change m.labels (Weight.vacuum _ _) = _
    exact quantumModel_labels_vacuum _ _
  · exact square_of_charge (TypeB.LevelTwo.points p 1)
      (TypeB.LevelTwo.points_dim p 1) (TypeB.charge_eq p _)
  · intro j
    exact (quantumModel_fpDim (TypeB.exterior p (k := 2) le_rfl (j.val+1))).trans
      (TypeB.LevelTwo.gamma_dim p _ (by omega) (by omega))
  intro x
  exact (quantumModel_fpDim (TypeB.LevelTwo.spins p x)).trans (TypeB.LevelTwo.spin_dim p x)

end CatLib.WZW.Metaplectic
