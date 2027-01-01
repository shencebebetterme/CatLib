/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:42:46 +08:00
-/
import integrations.gln.ReducedWhittakerSum

/-! # Nonvanishing of a specialized Whittaker sum

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
PoincareSeries.lean. A unit at the chosen test and the normalized
spherical vector force a nonzero value after specialization.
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

open Cv Cv.Approximation₂ Cv.CentralCharacter₂
variable {L : Type} [Field L] {F : AdditiveCharacterFrame k K L}
  {r : ℕ} {a : P k K → E}
variable {s : Specialization L E}
    {w : Sat k K L} {Wh : Fam k K (r+2) → L}
    {κ κ' : Fam k K (r+1) → L} {t t' : Fam k K (r+1)}
    {T : Finset (P k K)}
open PoincareSeriesEigenforms Matrix

variable (hF : F.IsAdmissibleAdditiveCharacterFrame) (h : Sph F w Wh) (hk : Kap F t κ)
  (iWh : ∀ g, IsAdelicFamily g → Wh g ∈ s.O) (ik : ∀ g, κ g ∈ s.O)

  (iψ : ∀ x, F.ψ x ∈ s.O)

theorem Specialization.root_ne_one {x : L} (i : x ∈ s.O) {m : ℕ}
    (h : x^m = 1) (ne : x ≠ 1) (unit : (m : E) ≠ 0) : s.val x ≠ 1 := by
  intro e
  have d : ∑ j ∈ Finset.range m, x^j = 0 := by
    apply (mul_eq_zero.mp ((geom_sum_mul x m).trans (sub_eq_zero.mpr h))).resolve_right
    exact sub_ne_zero.mpr ne
  have a := Specialization.sum (Finset.range m) fun j _ =>
    (show s.relates x 1 from ⟨i,e⟩).pow j
  exact unit (by simpa [d,s.val_zero] using a.2.symm)

include hF h hk iWh ik iψ in
theorem reduced_nonzero (unit : (Nat.card k : E) ≠ 0) (nz : s.val (κ t) ≠ 0) :
    ∃ g, IsAdelicFamily g ∧ s.val (WhittakerCosetSum 1 Wh κ g 1) ≠ 0 := by
  have Y := enf purityMain_kf localAlgebraFacts_holds hF
  have p := ConverseTheoremTwists.PE_Pc_of_eigAt Y h hk (Or.inl rfl)
    fun V hV b hb => poincareSeries_eigAt purityMain_kf localAlgebraFacts_holds hF h hk
      (Or.inl rfl) hV hb
  have a1 : IsAdelicFamily (1 : Fam k K (r+1)) := Y.cst 1
  by_contra! h0
  have z (g b) (hg : IsAdelicFamily g) (hb : IsAdelicFamily b) :
      s.val (WhittakerCosetSum 1 Wh κ g b) = 0 := by
    obtain ⟨γ,hγ⟩ := ((kG1 purityMain_kf k K L _ _ _ _ (r+1) hF.1).2 F.T).2 b 2
    have ad := ad_mul (ConverseTheoremTwists.ad_up (ad_mul (Y.cst γ) hb)) hg
    rw [← p.l g b γ hg hb,← one_mul (cst γ * b),
      p.r1 (u := cst γ * b) (g := g) hF Y ad a1
        (fun z hz => (hγ z (Finset.mem_insert_of_mem hz)).1) (hγ _ vT)
        fun V _ => by simp [mul_assoc],h0 _ ad]
  have := hF.1.1
  have := infPl_holds k K hF.1.2.1
  obtain ⟨V,v⟩ := Infinite.exists_notMem_finset F.T
  obtain ⟨ψ,⟨_,_,_,_,_,x,_,hx⟩,hψ⟩ := (frame hF (kG1 purityMain_kf) V).2
  rw [hψ] at hx
  have uψ (y) : F.ψ y ^ Nat.card k = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero',AddChar.map_zero_eq_one]
  let y := x / (F.pi V:K) / (F.pi V : K) ^ (WhittakerUnfolding.K0 F V)
  have hy : s.val (psA F V y) ≠ 1 := Specialization.root_ne_one (iψ _) (uψ _) hx unit
  let g : Fam k K (r+2) := tp F.pi fun i => ((i : ℕ) : ℤ) • F.D
  have hg : IsAdelicFamily g := isAdelicFamily_tp_of_units _ _
  have w₀ := reduced_whittaker hF h hk iWh ik iψ v hy z hg
  have a : IsAdelicFamily (Cv.on F t) := ad_fin F.T fun U m => by simp [Cv.on,m]
  have e := whittaker_zero w₀ Y.cst (V := V) (y := y) hy _ a
  rw [ConverseTheoremTwists.tr_ad a,PoincareSeriesTerm,← hk.1,
    sph_congr h (g' := g) (fun U m => by simp [Cv.on,m,ConverseTheoremTwists.up_id]),
    show Wh g = 1 from h.2.2.2.2,one_mul] at e
  exact nz e

include hF h hk iWh ik iψ in
theorem specialized_form (hl : Nonempty (L ≃+* ℂ))
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (hk' : Kap F t' κ')
    (unit : (Nat.card k : E) ≠ 0) (nz : s.val (κ t) ≠ 0)
    (eig : ∀ x ∉ F.T, s.relates (eigenvalue F w r x) (a x))
    (cmp : Compares s F T Wh κ κ') : Realizes (r+2) a F.T :=
  cmp.realizes hF hl hw h hk hk' iWh (series_integral hF h hk iWh ik)
    (reduced_nonzero hF h hk iWh ik iψ unit nz) eig

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.root_ne_one, ``Modular.reduced_nonzero, ``Modular.specialized_form] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
