/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:07:22 +08:00
-/
import integrations.gln.CurveTame

/-! # Tameness of the companions supplied by GLN

On pro-p elements the new companion acts unipotently, hence trivially at a coefficient prime different from p.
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


theorem LocalFactors.transfer_tame (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (κ : ℂ ≃+* PadicAlgCl l) (ι : ℂ ≃+* PadicAlgCl m)
    (σ : Gal K l (finrank ℂ V)) (π : Gal K m (finrank ℂ V))
    (a : CurveTame S σ.ρ)
    (un : ∀ v : P ka K, π.Unr v ↔ σ.Unr v)
    (roots : ∀ v : P ka K, σ.Unr v → ∃ U, σ.HasFrobeniusRootsAt v U ∧
      π.HasFrobeniusRootsAt v (U.map (κ.symm.trans ι)) ∧
      ∀ z ∈ U, ∀ io : PadicAlgCl l →+* ℂ, ‖io z‖ = 1) :
    CurveTame S π.ρ := by
  obtain ⟨α,β,c,d,c₁,d₁,src,tgt,data⟩ :=
    open_pure_of_comparison (V := V) κ ι σ π a.outside un roots
  constructor
  · rintro v hv g ⟨s,hs,hg⟩
    exact (un v).mpr (a.unr v hv) s hs g hg
  intro p hp cp v hv g hg h
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have z : α g = 1 := (c₁ _).mpr (a.primary p hp cp v hv g hg h)
  exact (d₁ _).mp (Inertia.primary_trivial
    (hp.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff ka p m).mpr hm)).symm d h
    (facts.unipotent hK hl hm c d src tgt data v g hg
      (by rw [z,sub_self]; exact ⟨1,pow_one _⟩)) hp.pos)

theorem LocalFactors.transfer_tame_rank {n : ℕ} (facts : LocalFactors)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (κ : ℂ ≃+* PadicAlgCl l) (ι : ℂ ≃+* PadicAlgCl m)
    (σ : Gal K l n) (π : Gal K m n)
    (a : CurveTame S σ.ρ)
    (un : ∀ v : P ka K, π.Unr v ↔ σ.Unr v)
    (roots : ∀ v : P ka K, σ.Unr v → ∃ U, σ.HasFrobeniusRootsAt v U ∧
      π.HasFrobeniusRootsAt v (U.map (κ.symm.trans ι)) ∧
      ∀ z ∈ U, ∀ io : PadicAlgCl l →+* ℂ, ‖io z‖ = 1) :
    CurveTame S π.ρ := by
  obtain ⟨V,_,_,_,e⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : FiniteDimensional ℂ V), n = finrank ℂ V :=
    ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,by simp⟩
  subst n
  exact facts.transfer_tame (V := V) hK hl hm κ ι σ π a un roots

open Lean in
run_cmd do
  for name in [``LocalFactors.transfer_tame, ``LocalFactors.transfer_tame_rank] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
