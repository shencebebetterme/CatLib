/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:40:47 +08:00
-/
import integrations.gln.ResidueTests
import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticCuts

/-! # Reducing coefficients first at a place and then at a series depth
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

variable {L : Type} [Field L]

namespace Specialization
variable (s : Specialization L (SeriesClosure ℓ))

def order : Subring L :=
  (((seriesOrder ℓ).toSubring.comap s.map).map s.O.subtype)

theorem mem_order {x : L} : x ∈ s.order ↔ x ∈ s.O ∧ s.val x ∈ seriesOrder ℓ := by
  constructor
  · rintro ⟨⟨x,h⟩,e,rfl⟩
    exact ⟨h,(apply (s := s) h).symm ▸ (show s.map ⟨x,h⟩ ∈ seriesOrder ℓ from e)⟩
  rintro ⟨h,e⟩
  rw [apply h] at e
  exact ⟨⟨x,h⟩,e,rfl⟩

def first : s.order →+* seriesOrder ℓ :=
  (s.map.comp (Subring.inclusion (show s.order ≤ s.O from fun _ h => ((s.mem_order).mp h).1)
    )).codRestrict (seriesOrder ℓ).toSubring (fun x => by
      obtain ⟨h,u⟩ := s.mem_order.mp x.2
      rw [apply h] at u
      exact u)

theorem first_val (x : s.order) : (s.first x : SeriesClosure ℓ) = s.val x :=
  (apply (s := s) (s.mem_order.mp x.2).1).symm

def reduce (n : ℕ) : s.order →+* seriesCut ℓ n := (seriesReduce ℓ n).comp s.first

def congruent (n : ℕ) (x y : L) : Prop :=
  ∃ (hx : x ∈ s.order) (hy : y ∈ s.order), s.reduce n ⟨x,hx⟩ = s.reduce n ⟨y,hy⟩

theorem equal_of_congruent {x y : L} (h : ∀ n, s.congruent (n+1) x y) : s.equal x y := by
  obtain ⟨p,q,_⟩ := h 0
  refine ⟨(s.mem_order.mp p).1,(s.mem_order.mp q).1,?_⟩
  have e : s.first ⟨x,p⟩ = s.first ⟨y,q⟩ := by
    apply series_separated ℓ
    rintro (_|n)
    · apply (cut_eq _ _ _ _).mpr
      rw [pow_zero,one_smul]
      exact (seriesOrder ℓ).toSubmodule.sub_mem (s.first _).property (s.first _).property
    obtain ⟨_,_,t⟩ := h n
    exact t
  exact (s.first_val ⟨x,p⟩).symm.trans
    ((congrArg Subtype.val e).trans (s.first_val ⟨y,q⟩))

end Specialization

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.mem_order, ``Modular.Specialization.first_val, ``Modular.Specialization.equal_of_congruent] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
