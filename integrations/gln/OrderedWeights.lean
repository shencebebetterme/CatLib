/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:32:41 +08:00
-/
import integrations.gln.OrderedChart
import integrations.gln.WeightedPentagons
import integrations.gln.OneCusp
import CatLib.FusionCategory.Frobenius.OrderedWeights
import Lean.Util.CollectAxioms

/-! # Common weighted words and operators for the ordered sphere -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 460000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

theorem reversal (u : IsGrothendieckTeichmullerPair m f) :
    evaluate second first f = f⁻¹ := by
  rw [Tripod.ev_eq]
  exact eq_inv_of_mul_eq_one_right u.two

theorem weighted_ordered (r n : ℕ) (hr : 0 < r) (hn : 0 < n) : WeightedOrdered r n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨D,d⟩ := chart r n
    refine ⟨D,?_⟩
    intro ℓ i κ p hp ne U o a
    obtain ⟨m,f,u,bm,b,s,e⟩ := Tripod.near_tested (κ := κ) hp ne o a r hr
    obtain ⟨σ,onto,c,w⟩ := d u bm
    exact ⟨f,b,σ,ordered_coherent _ _ (Tripod.five u),reversal u,s.word hp ne hr bm,
      onto,c,(act m f).toMonoidHom,u.bij.2,w,e⟩

open Lean in
run_cmd do
  for name in [``reversal, ``ordered_periodic, ``Testing.splitting,
      ``weighted_ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Bands
