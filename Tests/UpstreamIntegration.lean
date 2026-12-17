/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:12:17 +08:00
-/
import CatLib.Models.SlTwo.LowLevels
import CatLib.Models.SlTwo.Catalog
import CatLib.FusionCategory.ClosedSimpleRibbon
import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols
import CatLib.TensorCategory.Recoupling.HomCoordinates
import CatLib.Models.EvenE6.Recoupling
import CatLib.TensorCategory.Pivotal.TraceIdentities
import CatLib.TensorCategory.Unitary.Modular
import CatLib.CategoryTheory.Dagger.Norm
import CatLib.Modular.Centralizer
import CatLib.Models.TambaraYamagami.Catalog
import CatLib.Models.TambaraYamagami.Cyclic
import CatLib.Models.TambaraYamagami.Dimension
import CatLib.FusionCategory.FusionChannels.Gauge
import CatLib.Models.Fibonacci.Category
import CatLib.Models.Ising.Category
import CatLib.Models.Ising.TambaraYamagami
import Lean.Util.CollectAxioms

/-! # Downstream clients and axiom checks for the integrated results -/

open CategoryTheory CatLib
namespace UpstreamIntegration

example {C : Type*} [Category* C] [UMTC C] {X Y : C} (f : X ⟶ Y) :
    CStarCategory.norm (dagger f) = CStarCategory.norm f :=
  CStarCategory.norm_dagger f

example {C : Type*} [Category* C] [UMTC C] (i : SimpleClass C) :
    (∀ j : SimpleClass C, Centralizes i.rep j.rep) ↔ i = fusionUnitClass ℂ :=
  ModularFusionCategory.centralizes_simples_iff ℂ i

example : RankFour.Model.tambaraYamagamiC3.table.globalFPDim = 6 := by
  rw [TambaraYamagami.cyclicThree_table, TambaraYamagami.globalFPDim_eq, ZMod.card]
  norm_num

example (u : Fibonacci.Label → Fibonacci.Label → Fibonacci.Label → ℂˣ) :
    Recoupling.SatisfiesPentagon (fun a b c => (Fibonacci.allowed a b c).toNat)
      (Recoupling.gaugeTransform u Fibonacci.F) := Fibonacci.recoupling.pentagon_gauge u

example (u : Ising.Label → Ising.Label → Ising.Label → ℂˣ) :
    Recoupling.SatisfiesPentagon (fun a b c => (Ising.fusion a b c).toNat)
      (Recoupling.gaugeTransform u Ising.associator) := Ising.recoupling.pentagon_gauge u

-- The multiplicity-two x ⊗ x channel gives six, rather than three, recoupling paths.
example : Fintype.card (EvenE6.rules.LeftPath 2 2 2 2) = 6 := by decide +kernel

example : EvenE6.recoupling.fMatrix 2 2 2 2 * EvenE6.recoupling.invFMatrix 2 2 2 2 = 1 :=
  EvenE6.recoupling.fMatrix_mul_invFMatrix 2 2 2 2

example (i : Fin 3) : (RankThree.table .evenSU2Five).fpDim i = SlTwo.qdim 5 (SlTwo.evenWeight 5 i) := by
  rw [SlTwo.evenSU2Five_table, SlTwo.evenTable_fpDim]

noncomputable example {C : Type*} [Category* C] [M : UMTC C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (S : ClosedSimpleClasses ℂ C) [DecidablePred S.mem]
    (h : ((M.ribbon.sMatrix ℂ).submatrix (Subtype.val (p := S.mem)) Subtype.val).det ≠ 0) :
    ModularFusionCategory ℂ S.Category := S.modularFusionCategory M.ribbon h

run_cmd
  let accepted := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``SlTwo.table_laws, ``SlTwo.evenTable_laws, ``SlTwo.evenTable_globalFPDim,
      ``SlTwo.verlinde, ``SlTwo.balancing, ``SlTwo.isUnit_evenSMatrix, ``SlTwo.sMatrix_fibonacci,
      ``SlTwo.twist_fibonacci, ``SlTwo.twist_level_two_spin_ne, ``SlTwo.levelElevenEven_table,
      ``ClosedSimpleClasses.restrictRibbon_sMatrix, ``ClosedSimpleClasses.modularFusionCategory,
      ``FusionMultiplicity.Rules.Recoupling.ext, ``FusionMultiplicity.Rules.BraidingSymbols.card_slot_swap,
      ``Recoupling.homMatrix_hexagon_forward, ``Recoupling.homMatrix_hexagon_reverse,
      ``CStarCategory.norm_dagger, ``CStarCategory.norm_unitary_comp,
      ``SphericalCategory.trace_mate, ``Centralizes.of_mono_right, ``Centralizes.of_epi_right,
      ``ModularFusionCategory.centralizes_simples_iff, ``Recoupling.gaugeTransform_iff,
      ``TambaraYamagami.globalFPDim_eq, ``TambaraYamagami.table_laws, ``TambaraYamagami.dimensionHom, ``TambaraYamagami.pentagon_iff,
      ``TambaraYamagami.cyclic_pentagon, ``TambaraYamagami.not_satisfiesPentagon_zmod3_flipped_phase,
      ``Ising.hadamard_eq_cyclicTau, ``Ising.associator_eq_tambaraYamagami,
      ``TambaraYamagami.ising_table, ``TambaraYamagami.cyclicThree_table,
      ``TambaraYamagami.cyclicFour_table, ``TambaraYamagami.kleinFour_table,
      ``TambaraYamagami.cyclicFive_table] do
    for axiomName in ← Lean.collectAxioms decl do
      unless accepted.contains axiomName do
        throwError "{decl} depends on {axiomName}"

end UpstreamIntegration
