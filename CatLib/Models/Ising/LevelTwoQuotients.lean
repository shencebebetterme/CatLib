/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:17:39 +08:00
-/
module

public import CatLib.Models.Ising.LevelTwo
public import CatLib.Models.SlTwo.QuantumRibbon
public import CatLib.TemperleyLieb.TiltingMonoidal

/-! # The level-two diagram and quantum trace quotients

At level two an equivalence necessarily carries the fundamental simple
to the fundamental simple. The self-pairing trace therefore detects
unmarked tensor equivalence to each quotient. The positive diagram loop
and the principal quantum parameter give opposite Ising tensor classes.
The ribbon on the principal quotient is the one transported by the Weyl
comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory TensorCategory FusionCenter RibbonStructure
open _root_.CatLib.TambaraYamagami QuantumSL2 TemperleyLieb
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]

/-- An intrinsic test for equivalence using the self-pairing traces. -/
theorem Marking.tensor_iff_trace (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ (cyclicTau 2 Q.sign)⁻¹ = (cyclicTau 2 R.sign)⁻¹ := by
  rw [← Q.based_iff R, Q.based_iff_sign, inv_inj]
  refine ⟨fun e => congrArg (cyclicTau 2) e, fun h => ?_⟩
  have ne : (Real.sqrt (2 : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  exact Units.ext (Int.cast_injective (α := ℂ) ((div_left_inj' ne).mp h))

section Pieri
variable {d : SchurGenerators ℂ (SlTwo.Weight 2) C} {V : C} (p : SlTwo.Pieri d V (Nat.zero_lt_succ 1))

/-- The based ring carried by any level-two Pieri presentation. -/
def Marking.ofPieri : Marking C :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) C d.simpleClassEquiv
    (p.categoryTable_eq.trans SlTwo.ising_table.symm)).identification

/-- Read the Ising trace parameter directly from the fundamental loop. -/
theorem trace_of_pieri (a : ExactPairing V V) {δ : ℂ}
    (h : a.coevaluation' ≫ a.evaluation' = δ • 𝟙 (𝟙_ C)) :
    (cyclicTau 2 (Marking.ofPieri p).sign)⁻¹ = δ := by
  let Q := Marking.ofPieri p
  let := p.simple
  let := SimpleClass.fintype ℂ C
  have e : V ≅ (Q.indices 1).rep := p.one.some.symm ≪≫ (d.simpleClassRepIso 1).symm
  have n : ¬ IsTensorInvertible V := by
    intro hv
    have h₁ := (RankThree.model_tensorInvertible_iff .ising Q.indices Q.indices_unit
      Q.table 1).mp (hv.of_iso e)
    exact (by decide : (1 : Fin 3) ∉ RankThree.invertibleLabels .ising) h₁
  exact (Q.spin_trace n a).symm.trans ((pairingTrace_eq_iff ℂ a a _).mpr h)

end Pieri

theorem positive_trace : (cyclicTau 2 1)⁻¹ = loopValue 2 := by
  norm_num [cyclicTau, loopValue, Real.cos_pi_div_four]
  ring

theorem negative_trace : (cyclicTau 2 (-1))⁻¹ = -loopValue 2 := by
  rw [← positive_trace]
  simp [cyclicTau, div_eq_mul_inv]

/-- The additive Jones–Wenzl completion realizes the native category of
Ising lines as a linear tensor category. -/
theorem native_completion : IsTensorEquivalent ℂ Category (Completion 2) := by
  let := completionFusionCategory (ℓ := 2) (by decide)
  let p := completionPieri (ℓ := 2) (by decide)
  rw [nativeMarking.tensor_iff_trace (Marking.ofPieri p), native_sign, positive_trace]
  exact (trace_of_pieri p (completionPairing 2) (completionPairing_loop 2)).symm

theorem completion_not_levelTwo : ¬ IsTensorEquivalent ℂ (Completion 2) (SlTwo.SU2 2) :=
  fun h => not_tensorEquivalent_levelTwo (native_completion.trans h)

variable {q r : ℂˣ} (hq : IsPrimitiveRoot ((q : ℂ)^2) (2+2))
    (hr : IsPrimitiveRoot ((r : ℂ)^2) (2+2))

/-- No generator-preservation condition is imposed on the equivalence. -/
theorem Marking.tilting_iff (Q : Marking C) :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ C (Tilting.Quotient q) ↔
      (cyclicTau 2 Q.sign)⁻¹ = -quantumInteger ℂ q 2 := by
  let := Weyl.tensorStable hq
  let := Weyl.fusionCategory hq (by decide)
  let p := Weyl.pieri hq (by decide)
  rw [Q.tensor_iff_trace (Marking.ofPieri p),
    trace_of_pieri p (Weyl.fundamentalPairing hq (by decide))
      (Weyl.fundamentalPairing_loop hq (by decide))]

/-- The quantum parameter is determined up to inversion. -/
theorem tilting_equivalence_iff :
    letI := Weyl.tensorStable hq
    letI := Weyl.tensorStable hr
    IsTensorEquivalent ℂ (Tilting.Quotient q) (Tilting.Quotient r) ↔ q = r ∨ q = r⁻¹ := by
  let := Weyl.tensorStable hq
  let := Weyl.tensorStable hr
  let := Weyl.fusionCategory hq (by decide)
  let p := Weyl.pieri hq (by decide)
  rw [(Marking.ofPieri p).tilting_iff hr,
    trace_of_pieri p (Weyl.fundamentalPairing hq (by decide))
      (Weyl.fundamentalPairing_loop hq (by decide)), neg_inj,
    Weyl.quantumInteger_two_eq_iff hq hr]

theorem native_tilting_iff :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ Category (Tilting.Quotient q) ↔
      q = -Weyl.principal 2 ∨ q = (-Weyl.principal 2)⁻¹ := by
  let := Weyl.tensorStable hq
  rw [nativeMarking.tilting_iff hq, native_sign, positive_trace, loopValue_neg_principal,
    neg_inj, eq_comm, Weyl.quantumInteger_two_eq_iff hq (neg_principal_primitive 2)]

theorem levelTwo_tilting_iff :
    letI := Weyl.tensorStable hq
    IsTensorEquivalent ℂ (SlTwo.SU2 2) (Tilting.Quotient q) ↔
      q = Weyl.principal 2 ∨ q = (Weyl.principal 2)⁻¹ := by
  let := Weyl.tensorStable hq
  rw [levelTwoMarking.tilting_iff hq, levelTwo_sign, negative_trace, neg_inj,
    loopValue_eq_qint (Weyl.principal_primitive 2) (Weyl.principal_val 2),
    eq_comm, Weyl.quantumInteger_two_eq_iff hq (Weyl.principal_primitive 2)]

open scoped QuantumSL2.Weyl.Principal in
/-- The positive ribbon on the principal tilting quotient has charge `ζ³`. -/
theorem principal_ribbon :
    EquivalentOver ℂ (Weyl.Principal.ribbon 2) (chargeAt 1).ribbon :=
  ((equivalentOver_iff_isRibbonEquivalent ℂ _ _).mpr
    (Weyl.Principal.ribbon_equivalent 2)).trans levelTwo_ribbon

end CatLib.Ising
