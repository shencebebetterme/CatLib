/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:39:22 +08:00
-/
import integrations.gln.DegreeColumns

/-! # Recovering point values from integral combinations of eigenform tests

The eigenforms are combined before specialization. A linear combination
is tested whenever its pairing preserves integrality on all admissible
inputs in that degree. This allows denominator cancellation inside a
congruent family of eigenforms.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding HeckeRootBoundMain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {x : P ka K}

def tests (F : AdditiveCharacterFrame ka K Om) (x : P ka K) (k : ℕ) :
    Submodule Om (ResidueVectorForm Om x k) :=
  Submodule.span Om {φ | ∃ A, IsLowerResidueVectorForm F x A 1 φ}

theorem evaluation [CharZero Om] (hF : F.IsAdmissibleAdditiveCharacterFrame) (ι : Om ≃+* ℂ)
    (hx : x ∉ F.T) (g : Fam ka K (k+1)) (hg : IsAdelicFamily g)
    (ξ : Fin (k+1) → Lo.κ x.1) :
    ∃ φ ∈ tests F x k, ∀ D, Admissible F x D → pairing F x (dg g) φ D = D g ξ := by
  have := hF.1.1
  have := hF.1.2.2.1
  have := fin_res purityMain_kf hF x
  let _ := Fintype.ofFinite (Lo.κ x.1)
  let hK := hF.1.2.1
  let W := (tests F x k).map (integrate hK F x k (dg g))
  have : FiniteDimensional Om W := finite_image hK _ _
  have mem : value F x g ξ ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro D hD
    have z := separate hF ι hx (D := D.val) D.property g hg fun A φ hφ => by
      have m : integrate hK F x k (dg g) φ ∈ W :=
        ⟨φ,Submodule.subset_span ⟨A,hφ⟩,rfl⟩
      exact (functional_apply hK _ φ D).symm.trans
        ((Submodule.mem_dualCoannihilator D).mp hD _ m)
    exact congrFun z ξ
  obtain ⟨φ,hφ,e⟩ := mem
  exact ⟨φ,hφ,fun D h => (functional_apply hK _ φ ⟨D,h⟩).symm.trans
    (DFunLike.congr_fun e ⟨D,h⟩)⟩

def IntegralTest (O : Subring Om) (F : AdditiveCharacterFrame ka K Om)
    (x : P ka K) (d : ℤ) (φ : ResidueVectorForm Om x k) : Prop :=
  φ ∈ tests F x k ∧ ∀ D, Admissible F x D →
    (∀ g, IsAdelicFamily g → dg g = d → ∀ ξ, D g ξ ∈ O) → pairing F x d φ D ∈ O

theorem integral_evaluation [CharZero Om] (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (ι : Om ≃+* ℂ) (hx : x ∉ F.T) (g : Fam ka K (k+1)) (hg : IsAdelicFamily g)
    (ξ : Fin (k+1) → Lo.κ x.1) :
    ∃ φ : ResidueVectorForm Om x k,
      (∀ O, IntegralTest O F x (dg g) φ) ∧
      ∀ D, Admissible F x D → pairing F x (dg g) φ D = D g ξ := by
  obtain ⟨φ,hφ,e⟩ := evaluation hF ι hx g hg ξ
  refine ⟨φ,fun O => ⟨hφ,fun D h z => ?_⟩,e⟩
  rw [e D h]
  exact z g hg rfl ξ

open Lean in
run_cmd do
  for name in [``evaluation,``integral_evaluation] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
