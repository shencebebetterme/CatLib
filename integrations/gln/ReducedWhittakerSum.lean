/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:41:57 +08:00
-/
import integrations.gln.IntegralWhittakerSum

/-! # The Whittaker expansion of a vanishing specialized function

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
PoincareSeries.lean. Specialization commutes with finite Fourier inversion
without any restriction on the order of a Hecke quotient.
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

include hF h hk iWh ik iψ in
theorem reduced_whittaker {V : P k K} (v : V ∉ F.T) {x : K}
    (hx : s.val (psA F V x) ≠ 1)
    (z : ∀ g b, IsAdelicFamily g → IsAdelicFamily b → s.val (WhittakerCosetSum 1 Wh κ g b) = 0)
    {g : Fam k K (r+2)} (hg : IsAdelicFamily g) :
    IsWhittakerFunction₂ F.om (s.character F.ψ iψ) 0
      (fun b => s.val (ConverseTheoremTwists.tr (PoincareSeriesTerm 1 Wh κ g) b)) := by
  have e := enf purityMain_kf localAlgebraFacts_holds hF
  refine ⟨?_,?_,?_⟩
  · intro n b hn hb
    dsimp only
    rw [ConverseTheoremTwists.tr_ad (ad_mul hn.1 hb),ConverseTheoremTwists.tr_ad hb,
      pt_N purityMain_kf localAlgebraFacts_holds hF h hk (.inl rfl) hg hn hb]
    exact ((Specialization.value (s := s) (iψ _)).mul
      (Specialization.value (term_integral hF iWh ik hg hb))).2
  · intro b hb
    dsimp only
    rw [ConverseTheoremTwists.truncation_eq_zero_of_not_isAdelicFamily hb,s.val_zero]
  intro b hb
  simp only [fun γ => ConverseTheoremTwists.tr_ad (f := PoincareSeriesTerm 1 Wh κ g)
    (ad_mul (e.cst γ) hb)]
  have fi := pt_fin purityMain_kf localAlgebraFacts_holds hF h hk (.inl rfl) hg hb
  have small {a : L} (m : s.val a ≠ 0) : a ≠ 0 := fun z => m (z ▸ s.val_zero)
  refine ⟨fi.subset fun _ c => small c.2,?_⟩
  let χ := s.character (psA F V) fun _ => iψ _
  have χx : χ x ≠ 1 := hx
  let U := GL (Fin (r+1)) K ⧸ UpperUnitriangularSubgroup₂ (r+1) K
  let f (c : U) := PoincareSeriesTerm 1 Wh κ g (cst c.out⁻¹ * b)
  have van (u : Fin (r+1) → K) :
      ∑ c ∈ fi.toFinset, χ (c.out⁻¹.val (Fin.last r) ⬝ᵥ u) * s.val (f c) = 0 := by
    have sig := Specialization.sum (s := s) fi.toFinset fun c _ =>
      (Specialization.value (s := s)
        (show psA F V (c.out⁻¹.val (Fin.last r) ⬝ᵥ u) ∈ s.O from iψ _)).mul
        (Specialization.value (term_integral hF iWh ik hg (ad_mul (e.cst c.out⁻¹) hb)))
    refine sig.2.symm.trans (Eq.trans ?_
      (z _ b (ad_mul (ad_single V ((up (b V))⁻¹ * Cv.col u * up (b V))) hg) hb))
    apply congrArg s.val
    rw [← finsum_eq_sum_of_support_subset _ fun c m =>
      fi.mem_toFinset.mpr (right_ne_zero_of_mul m)]
    exact finsum_congr fun c => translated_term hF h v hg hb u c κ
  rw [Pi.zero_apply,← four χ χx fi.toFinset (fun c => c.out⁻¹.val (Fin.last r))
    (fun c => s.val (f c)) van (Pi.single (Fin.last r) 1),Finset.sum_filter,
    finsum_eq_sum_of_support_subset (s := fi.toFinset)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [finsum_eq_if]
    refine if_congr ⟨fun a => isMirabolicMatrix_inv (γ := c.out⁻¹) fun j => by
      rw [a,Pi.single_apply],fun a => funext fun j => by
      rw [isMirabolicMatrix_inv a,Pi.single_apply]⟩ rfl rfl
  · intro c m
    rw [Function.mem_support,finsum_eq_if] at m
    exact fi.mem_toFinset.mpr (small (ite_ne_right_iff.mp m).2)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.reduced_whittaker] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
