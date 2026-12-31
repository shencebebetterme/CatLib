/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:38:02 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameGenerator
import integrations.gln.CurveTame
import AnabelianGeometry.Foundations.Valuations.TameInertia.Main
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SylowRestrictScalars

/-! # Generating the full tame inertia of a function field

Use GLN's Frattini form separately at each auxiliary prime. The
conjugators are wild, so the primary part of every finite tame
quotient belongs to a single cyclic subgroup.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000


variable {K k : Type} [Field K] [Field k] [Algebra k K]
  {w : ClosureValuationSubring K} {p : ℕ}

theorem pro_prime_iff (p : ℕ) (x : GK K) : Primary p x ↔ IsProPrimeElement p x := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  rw [← proL_iff_isProPrimeElement]
  exact ⟨fun h N o => (h.eventually_mem (o.mem_nhds N.one_mem)).exists,
    fun h => (primary_iff x).mpr fun N => h N.toSubgroup N.isOpen⟩

variable [Finite k] [CharP k p] [Fact p.Prime]

theorem inertia_spans (hK : B.IsFunField k K) (nt : w ≠ ⊤) :
    PrimarySpans p (InertiaGroupAt w) := by
  intro r hr rp
  have : Fact r.Prime := ⟨hr⟩
  let I := InertiaGroupAt w
  obtain ⟨t,_,m,a,b,_⟩ := tame_generator_and_frattini_decomposition p k K (Cl K)
    ⟨Fact.out,inferInstance,inferInstance,hK,inferInstance⟩ r rp w nt
  let g : I := ⟨t,mem_inertiaGroupAt_iff.mpr ((isInertiaElement_iff_inertAt t w).mp m)⟩
  refine ⟨g,Primary.subgroup ((pro_prime_iff r t).mpr a),?_⟩
  intro x hx
  obtain ⟨z,j,kz,v,hv⟩ := b x.val
    ((isInertiaElement_iff_inertAt _ _).mpr (mem_inertiaGroupAt_iff.mp x.property))
    ((pro_prime_iff _ _).mp (hx.map I.subtype continuous_subtype_val))
  let y : I := ⟨z,mem_inertiaGroupAt_iff.mpr ((isInertiaElement_iff_inertAt z w).mp j)⟩
  refine ⟨y,Primary.subgroup ((pro_prime_iff p z).mpr kz),?_⟩
  have e : Topology.IsInducing I.subtype := Topology.IsInducing.subtypeVal
  rw [e.closure_eq_preimage_closure_image,← Subgroup.coe_map,MonoidHom.map_zpowers]
  exact mem_closure_zpowers_of_isPadicPow r _ _ a v hv

theorem inertia_generator (hK : B.IsFunField k K) (nt : w ≠ ⊤) :
    ∃ t : GK K, TameGenerator p (InertiaGroupAt w) t := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have cl : IsClosed (InertiaGroupAt w : Set (GK K)) := by
    convert InertiaClosedness.isClosed_inert (K := K) w using 1
    exact Set.ext fun _ => mem_inertiaGroupAt_iff
  have : CompactSpace (InertiaGroupAt w) := isCompact_iff_compactSpace.mp cl.isCompact
  exact (inertia_spans hK nt).generator

open Lean in
run_cmd do
  for name in [``pro_prime_iff, ``inertia_spans, ``inertia_generator] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
