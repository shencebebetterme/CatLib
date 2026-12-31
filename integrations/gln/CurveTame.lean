/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:06:29 +08:00
-/
import integrations.gln.CompanionUnipotence
import CatLib.FusionCategory.Frobenius.QuasiRigid.PrimaryRoots

/-! # Tame systems on a punctured curve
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

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l m : ℕ} [Fact l.Prime] [Fact m.Prime]
  {S T : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ι : ℂ ≃+* PadicAlgCl m}
  {ρ τ : Representation ℂ (GK K) V}


variable {H J : Type} [Group H] [Group J] {u : GK K →* H} {d : ℕ}

/-- Tameness allows unipotent local monodromy of infinite order. -/
structure CurveTame (S : Finset (P ka K)) (u : GK K →* H) : Prop where
  outside : ∀ v ∉ S, (places ka K).Unramified u v
  primary : ∀ p : ℕ, p.Prime → CharP ka p → ∀ v ∈ S,
    ∀ g ∈ (places ka K).inertia v, Primary p g → u g = 1

omit [Finite ka] in
theorem FiniteTame.tame (h : FiniteTame S u) : CurveTame S u := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨r,_,o,kill⟩ := h.orders
  refine ⟨h.outside,?_⟩
  rintro p hp ch v hv g ⟨s,hs,a⟩ hg
  have cop := hp.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff ka p r).mpr o)
  have cl : IsClosed (InertiaGroupAt s : Set (GK K)) := by
    convert InertiaClosedness.isClosed_inert (K := K) s using 1
    exact Set.ext fun _ => mem_inertiaGroupAt_iff
  obtain ⟨y,hy,rfl⟩ := hg.root cop cl (mem_inertiaGroupAt_iff.mpr a)
  exact kill v hv y ⟨s,hs,mem_inertiaGroupAt_iff.mp hy⟩

omit [Finite ka] in
theorem CurveTame.of_inertia (h : CurveTame S u) {w : GK K →* J}
    (k : ∀ v : P ka K, ∀ g ∈ (places ka K).inertia v, u g = 1 → w g = 1) :
    CurveTame S w :=
  ⟨fun v hv g hg => k _ _ hg (h.outside v hv g hg),
    fun p hp cp v hv g hg q => k _ _ hg (h.primary p hp cp v hv g hg q)⟩

omit [Finite ka] in
theorem CurveTame.unr {σ : Gal K l d} (h : CurveTame S σ.ρ) (v) (hv : v ∉ S) :
    σ.Unr v := fun s hs g hg => h.outside v hv g ⟨s,hs,hg⟩

omit [Finite ka] in
theorem CurveTame.wildFree {σ : Gal K l d} (h : CurveTame S σ.ρ) : WildFree S σ := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  rintro p hB g ⟨⟨s,_,⟨v,hv,hs⟩,hg⟩,a⟩
  exact h.primary p hB.1 hB.2.2.2.1 v hv g ⟨s,hs.symm,hg⟩ ((primary_iff g).mpr a)

open Lean in
run_cmd do
  for name in [``FiniteTame.tame, ``CurveTame.of_inertia, ``CurveTame.wildFree] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
