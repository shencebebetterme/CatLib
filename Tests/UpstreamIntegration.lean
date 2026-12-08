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

run_cmd
  let accepted := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CStarCategory.norm_dagger, ``CStarCategory.norm_unitary_comp,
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
