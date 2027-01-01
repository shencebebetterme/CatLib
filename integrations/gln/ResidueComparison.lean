/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:46:05 +08:00
-/
import integrations.gln.SphericalIntegrality

/-! # A specialized converse theorem with only the local comparison as input

GLN provides the spherical vector. A normalized test is integral
on its support because both additive characters have integral values.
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

theorem kap_integral (hk : Kap F t κ) (e : κ t = 1)
    (iψ : ∀ x, F.ψ x ∈ s.O) (g) : κ g ∈ s.O := by
  by_cases z : κ g = 0
  · rw [z]; exact s.O.zero_mem
  obtain ⟨n,u,hn,m,v,d⟩ := hk.2.2.2.2 g z
  rw [hk.1 g,d,← hk.1,hk.2.2.2.1 _ _ m v,hk.2.1 _ _ hn,e,mul_one]
  exact s.O.mul_mem (iψ _) (iψ _)

theorem normalized_test (hF : F.IsAdmissibleAdditiveCharacterFrame) (r : ℕ) :
    ∃ (t : Fam k K (r+1)) (κ : Fam k K (r+1) → L), Kap F t κ ∧ κ t = 1 := by
  obtain ⟨κ,h⟩ := exists_Kap (k := r) hF (kG1 purityMain_kf)
  let t := tp F.pi (a0 F r)
  have nz : κ t ≠ 0 := h.2.2.1
  refine ⟨t,fun g => (κ t)⁻¹ * κ g,⟨fun g => congrArg _ (h.1 g),?_,
    mul_ne_zero (inv_ne_zero nz) nz,?_,fun g m => h.2.2.2.2 g (right_ne_zero_of_mul m)⟩,
    inv_mul_cancel₀ nz⟩
  · intro n g hn
    dsimp only
    rw [h.2.1 _ _ hn,mul_left_comm]
  intro g y m l
  dsimp only
  rw [h.2.2.2.1 _ _ m l,mul_left_comm]

def LocalComparison (s : Specialization L E) (F : AdditiveCharacterFrame k K L)
    (w : Sat k K L) (r : ℕ) : Prop :=
  ∀ Wh : Fam k K (r+2) → L, Sph F w Wh →
    ∃ (T : Finset (P k K)) (t t' : Fam k K (r+1)) (κ κ' : Fam k K (r+1) → L),
      Kap F t κ ∧ κ t = 1 ∧ Kap F t' κ' ∧ Compares s F T Wh κ κ'

theorem LocalComparison.form (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hl : Nonempty (L ≃+* ℂ)) (hw : HasRankAndHeckeDeterminant F (r+2) w)
    (unit : (Nat.card k : E) ≠ 0) (D : LaurentData s.O F w)
    (eig : ∀ x ∉ F.T, s.relates (eigenvalue F w r x) (a x))
    (cmp : LocalComparison s F w r) : Realizes (r+2) a F.T := by
  obtain ⟨Wh,h⟩ := w12_of purityMain_kf localAlgebraFacts_holds k K L F (r+1) hF hl w hw
  obtain ⟨T,t,t',κ,κ',hk,e,hk',c⟩ := cmp Wh h
  exact specialized_form hF h hk (D.spherical hF hw h) (kap_integral hk e D.1)
    D.1 hl hw hk' unit (by rw [e,s.val_one];exact one_ne_zero) eig c

end Modular

open Lean in
run_cmd do
  for name in [``Modular.kap_integral, ``Modular.normalized_test, ``Modular.LocalComparison.form] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
