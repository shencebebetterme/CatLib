/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:54:15 +08:00
-/
import integrations.gln.InertialMonodromy
import AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.UniquenessAtGoodPlaces
import AnabelianGeometry.Foundations.Valuations.TameInertia.WildInertiaOrder

/-! # Finite ramification of a continuous finite quotient

GLN supplies a finite set of excluded places for a finite normal extension. A finite extension whose fixing subgroup lies inside the chosen kernel suffices here.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

open NonintegralCoefficientPlaces PuncturedLineFrobeniusOrbits

theorem finite_branch (h : B.IsFunField ka K) {F : Type} [Group F]
    (f : GK K →* F) (o : IsOpen (f.ker : Set (GK K))) :
    ∃ S : Finset (P ka K), ∀ v ∉ S, (places ka K).Unramified f v := by
  obtain ⟨T,_,_,a⟩ := exists_finite_normal_fixing_mem _ o
  have z (τ : T ≃ₐ[K] T) : ∃ x, τ ≠ 1 → τ x ≠ x := by
    by_cases b : τ = 1
    · exact ⟨0,fun c => (c b).elim⟩
    obtain ⟨x,u⟩ := Function.ne_iff.mp (show (τ : T → T) ≠ id from
      fun e => b (AlgEquiv.ext (congrFun e)))
    exact ⟨x,fun _ => u⟩
  choose x hx using z
  have d : {v : P ka K | v.val ∈ bad T x}.Finite :=
    (bad_fin T h x).preimage Subtype.val_injective.injOn
  refine ⟨d.toFinset,?_⟩
  rintro v nv g ⟨s,hs,hg⟩
  have u : below s ∉ bad T x := by
    rw [hs]
    exact fun m => nv (d.mem_toFinset.mpr m)
  have e : g.restrictNormal T = 1 := by
    apply uniq T x hx s u
    intro σ τ
    change s.valuation (algebraMap T (Cl K) (g.restrictNormal T (σ (x τ))) -
      algebraMap T (Cl K) (σ (x τ))) < 1
    rw [AlgEquiv.restrictNormal_commutes]
    exact hg.2 _ (good_mem T x s u σ τ).1
  refine a g fun y hy => ?_
  have l := g.restrictNormal_commutes T ⟨y,hy⟩
  rw [e] at l
  exact l.symm

open Lean in
run_cmd do
  for name in [``finite_branch] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
