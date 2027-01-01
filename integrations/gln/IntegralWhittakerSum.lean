/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:41:23 +08:00
-/
import integrations.gln.SpecializedFourier

/-! # The coefficient ring and the last row of a spherical translate

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
PoincareSeries.lean. The translation formula is termwise and precedes reduction.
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

include hF iWh ik in
theorem term_integral {g : Fam k K (r+2)} {b : Fam k K (r+1)} (hg : IsAdelicFamily g)
    (hb : IsAdelicFamily b) : PoincareSeriesTerm 1 Wh κ g b ∈ s.O :=
  s.O.mul_mem (iWh _ (pt_ad purityMain_kf localAlgebraFacts_holds hF 1 hg hb)) (ik b)

include hF h hk iWh ik in
theorem series_integral (g : Fam k K (r+2)) (hg : IsAdelicFamily g) :
    WhittakerCosetSum 1 Wh κ g 1 ∈ s.O := by
  have m : IsAdelicFamily (1 : Fam k K (r+1)) := ad_K fun _ => one_mem _
  have a := pt_fin purityMain_kf localAlgebraFacts_holds hF h hk (.inl rfl) hg m
  exact (Specialization.finsum (s := s)
    (f := fun c : GL (Fin (r+1)) K ⧸ UpperUnitriangularSubgroup₂ (r+1) K =>
      PoincareSeriesTerm 1 Wh κ g (cst c.out⁻¹ * 1))
    a fun c => term_integral hF iWh ik hg
      (ad_mul ((enf purityMain_kf localAlgebraFacts_holds hF).cst _) m)).1

include hF h in
theorem translated_term {V : P k K} (v : V ∉ F.T) {g : Fam k K (r+2)} {b : Fam k K (r+1)}
    (hg : IsAdelicFamily g) (hb : IsAdelicFamily b) (u : Fin (r+1) → K)
    (c : GL (Fin (r+1)) K ⧸ UpperUnitriangularSubgroup₂ (r+1) K) (κ : Fam k K (r+1) → L) :
    psA F V (c.out⁻¹.val (Fin.last r) ⬝ᵥ u) *
        PoincareSeriesTerm 1 Wh κ g (cst c.out⁻¹ * b) =
      PoincareSeriesTerm 1 Wh κ
        (Pi.mulSingle V ((up (b V))⁻¹ * Cv.col u * up (b V)) * g) (cst c.out⁻¹ * b) := by
  have E₁ := enf purityMain_kf localAlgebraFacts_holds hF
  unfold PoincareSeriesTerm
  rw [← mul_assoc]
  congr 1
  refine Eq.trans ?_ ((spherical_mulSingle_unipotent_mul h v _ _
    (col_up matrix_identities_hold (c.out⁻¹.val *ᵥ u)).1
    (pt_ad purityMain_kf localAlgebraFacts_holds hF 1 hg (ad_mul (E₁.cst c.out⁻¹) hb))).symm.trans
    (congrArg _ (funext fun W => ?_)))
  · rw [(col_up matrix_identities_hold _).2]; rfl
  · by_cases e : W = V
    · subst W
      simp only [Pi.mul_apply,Pi.mulSingle_eq_same,cst,ConverseTheoremTwists.up_hom,
        one_mul,← mul_assoc,mul_inv_cancel_right,((matrix_identities_hold K r).2.1 u).2.2]
    · simp [e,cst]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.series_integral, ``Modular.translated_term] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
