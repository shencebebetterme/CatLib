/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:47:35 +08:00
-/
import integrations.gln.SeriesUnfolding

/-! # The series coefficients seen by the two residue tests

The test for the origin sums the original lower form over the residue
vectors, then places the sum at zero. It retains the same lower Hecke
data away from the auxiliary place.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding HeckeRootBoundMain ConverseTheoremTwists
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
    {A w : Sat ka K Om} {φ : ResidueVectorForm Om x k}

def adjust (b : Bool) (φ : ResidueVectorForm Om x k) : ResidueVectorForm Om x k :=
  if b then sph x (fun g => ∑ᶠ ξ, φ g ξ) else φ

theorem adjusted (hF : F.IsAdmissibleAdditiveCharacterFrame) (hx : x ∉ F.T)
    (hφ : IsLowerResidueVectorForm F x A 1 φ) (b : Bool) :
    (∀ ξ, Dat F {F.v,x} A 1 fun g => adjust b φ g ξ) ∧ IsMulVecEquivariant (adjust b φ) := by
  obtain ⟨z,e⟩ := LYm_iff_apply_zero_and_eqM.1 ((forall_ym_lc_iff_lYm _).1 hφ.1)
  cases b
  · exact ⟨hφ.2,e⟩
  have := fin_res purityMain_kf hF x
  let _ := Fintype.ofFinite (Lo.κ x.1)
  have E := PoincareSeriesEigenforms.enf purityMain_kf localAlgebraFacts_holds hF
  have a : Dat F {F.v,x} A 1 (fun g => ∑ᶠ ξ, φ g ξ) := by
    rw [show (fun g => ∑ᶠ ξ, φ g ξ) = (∑ ξ, fun g => φ g ξ) by
      funext g; simp only [Finset.sum_apply,finsum_eq_sum_of_fintype]]
    exact (FormsWithGivenData hF E hx k A 1).sum_mem fun ξ _ => hφ.2 ξ
  refine ⟨sph_dat a,fun g u hu ξ => ?_⟩
  simp only [adjust,ite_true,sph,finsum_eq_sum_of_fintype,e g u hu,
    residueMatrix_mulVec_eq_zero_iff hu]
  rw [show ∑ ξ, φ g (rm x u *ᵥ ξ) = ∑ ξ, φ g ξ from Equiv.sum_comp (mvE hu) (φ g)]

theorem adjusted_pairing (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hφ : IsLowerResidueVectorForm F x A 1 φ) (b : Bool)
    (s : GL (Fin (k+2)) K) (Wh : Fam ka K (k+2) → Om)
    (κ : Fam ka K (k+1) → Om) (d : ℤ) :
    pairing F x d φ (residueColumn F x b (WhittakerCosetSum s Wh κ)) =
      DegreePairing F x s Wh κ (adjust b φ) d := by
  have := fin_res purityMain_kf hF x
  let _ := Fintype.ofFinite (Lo.κ x.1)
  have z := (LYm_iff_apply_zero_and_eqM.1 ((forall_ym_lc_iff_lYm _).1 hφ.1)).1
  apply degreeClassIntegral_congr
  intro g hg
  cases b
  · refine finsum_congr fun ξ => ?_
    by_cases h : ξ = 0
    · simp [adjust,residueColumn,h,z]
    simp only [adjust,residueColumn,DD,tr_ad hg,ite_eq_right h]
    rfl
  simp only [adjust,ite_true,sph,finsum_eq_sum_of_fintype,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  by_cases h : ξ = 0
  · simp [residueColumn,h,z]
  simp only [residueColumn,DD,tr_ad hg,ite_true,ite_eq_right h]
  rfl

open Lean in
run_cmd do
  for name in [``adjusted, ``adjusted_pairing] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
