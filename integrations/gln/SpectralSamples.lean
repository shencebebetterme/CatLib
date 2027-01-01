/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:40:26 +08:00
-/
import integrations.gln.SpectralEvaluation

/-! # Reading either Whittaker coset sum with the same spectral test

The residue vector at zero is repeated on the nonzero vectors in a
separate test. Both tests then have zero value at the origin.

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/Main.lean.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding HeckeRootBoundMain ConverseTheoremTwists
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {x : P ka K} {w : Sat ka K Om}
    {U : Fam ka K (k+2) → Fam ka K (k+1) → Om}

theorem eigen_premises : EigenformDecompositionPremises := by
  obtain ⟨m0, -, lv, -, _, _, -, c0, -, _, _, _, _, -, -, zt, _, _, cl, _, ot, -, -, -, ir, -, -,
    _, _, _, _, _, _, _, -, -, dg, -, sc, -⟩ := purityMain_kf
  obtain ⟨_, _, _, -, -, _, gb, -⟩ := localAlgebraFacts_holds
  exact ⟨m0, lv, c0, zt, cl, ot, ir, dg, sc, gb⟩

def residueColumn (F : AdditiveCharacterFrame ka K Om) (x : P ka K) (b : Bool)
    (U : Fam ka K (k+2) → Fam ka K (k+1) → Om) : ResidueVectorForm Om x k :=
  fun g ξ => if ξ = 0 then 0 else DD F x U g (if b then 0 else ξ)

theorem column_admissible (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (p : TwoSumInvariances F w U) (hx : x ∉ F.T) (b : Bool) :
    Admissible F x (residueColumn F x b U) := by
  have E := PoincareSeriesEigenforms.enf purityMain_kf localAlgebraFacts_holds hF
  have c0 := isC0_lvl_DD hF E eigen_premises p hx
  have eq := eqM_DD hF E p hx
  refine ⟨fun ξ => ?_, (forall_ym_lc_iff_lYm _).2 (LYm_iff_apply_zero_and_eqM.2
    ⟨by simp [residueColumn],?_⟩),?_⟩
  · by_cases e : ξ = 0
    · simpa [residueColumn,e] using (Admissible.zero (F := F) (x := x) (k := k)).cusp ξ
    · simpa [residueColumn,e] using c0 (if b then 0 else ξ)
  · intro g u hu ξ
    cases b <;> simp [residueColumn,residueMatrix_mulVec_eq_zero_iff hu,eq g u hu]
  · intro g h ξ hh
    by_cases a : ξ = 0
    · simp [a,residueColumn]
    simpa [residueColumn,a,ell] using DD_mul_mulSingle_of_Iw (x := x) hF p g h
      (if b then 0 else ξ) hh

theorem read_column (hF : F.IsAdmissibleAdditiveCharacterFrame) (hx : x ∉ F.T)
    (ξ : Fin (k+1) → x.1) (y : Fam ka K (k+1)) (hy : IsAdelicFamily y) :
    ∃ b η, ∀ (w : Sat ka K Om) (U : Fam ka K (k+2) → Fam ka K (k+1) → Om),
      TwoSumInvariances F w U → U (gx F x ξ) y = residueColumn F x b U y η := by
  have E := PoincareSeriesEigenforms.enf purityMain_kf localAlgebraFacts_holds hF
  let a : Fin (k+1) → K := fun i => ξ i
  let r := fun i => red x (a i)
  refine ⟨decide (r = 0),if r = 0 then 1 else r,fun w U p => ?_⟩
  have e : U (gx F x ξ) y = DD F x U y r := by
    have t := p.rx hF E hx hy (col_K hF (one_mem _) (show ∀ i, a i ∈ x.1 from fun i => (ξ i).2)
      (fun i => WhittakerUnfolding.lift_mem (red x (a i)))
      (by simp [WhittakerUnfolding.residueMatrix_one₂,WhittakerUnfolding.red_lift]))
    rw [Pi.mulSingle_one,mul_one] at t
    rw [DD,tr_ad hy]
    exact t
  rw [e]
  by_cases z : r = 0 <;> simp [residueColumn,z]

theorem sum_invariances (hF : F.IsAdmissibleAdditiveCharacterFrame) (ι : Om ≃+* ℂ)
    {Wh : Fam ka K (k+2) → Om} {t κ} {s : GL (Fin (k+2)) K}
    (hw : HasRankAndHeckeDeterminant F (k+2) w) (h : Sph F w Wh)
    (a : Kap F t κ) (hs : s = 1 ∨ s = cy (k+2) K) :
    TwoSumInvariances F w (WhittakerCosetSum s Wh κ) := by
  have E := PoincareSeriesEigenforms.enf purityMain_kf localAlgebraFacts_holds hF
  exact PE_Pc_of_eigAt E h a hs ((whittakerSumInvariance_of purityMain_kf localAlgebraFacts_holds)
    ka K Om F k hF ⟨ι⟩ w Wh t κ hw h a s hs).2.1

theorem sample_pairing [CharZero Om] (hF : F.IsAdmissibleAdditiveCharacterFrame) (ι : Om ≃+* ℂ)
    (hx : x ∉ F.T) (ξ : Fin (k+1) → x.1) (y : Fam ka K (k+1)) (hy : IsAdelicFamily y) :
    ∃ (b : Bool) (φ : ResidueVectorForm Om x k),
      (∀ O, IntegralTest O F x (dg y) φ) ∧
      ∀ (w : Sat ka K Om) (Wh : Fam ka K (k+2) → Om) t κ (s : GL (Fin (k+2)) K),
        HasRankAndHeckeDeterminant F (k+2) w → Sph F w Wh → Kap F t κ →
        s = 1 ∨ s = cy (k+2) K →
        WhittakerCosetSum s Wh κ (gx F x ξ) y =
          pairing F x (dg y) φ (residueColumn F x b (WhittakerCosetSum s Wh κ)) := by
  obtain ⟨b,η,e⟩ := read_column hF hx ξ y hy
  obtain ⟨φ,hφ,j⟩ := integral_evaluation hF ι hx y hy η
  refine ⟨b,φ,hφ,fun w Wh t κ s d h a hs => ?_⟩
  have u := sum_invariances hF ι d h a hs
  exact (e w _ u).trans (j _ (column_admissible hF u hx b)).symm

open Lean in
run_cmd do
  for name in [``eigen_premises, ``column_admissible, ``read_column, ``sum_invariances,
      ``sample_pairing] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
