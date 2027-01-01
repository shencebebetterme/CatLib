/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:39:35 +08:00
-/
import integrations.gln.WhittakerPair

/-! # A converse theorem for specialized Whittaker sums

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
CentralCharacter.lean. There is no assumed modular eigenfunction.
Only the two coset sums at the approximation inputs are compared.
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

def eigenvalue (F : AdditiveCharacterFrame k K L) (w : Sat k K L)
    (r : ℕ) (x : P k K) : L :=
  F.sq ^ ((r+1) * x.deg * 1) * hC (w x) 1

theorem Compares.realizes (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hl : Nonempty (L ≃+* ℂ)) (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (hk : Kap F t κ) (hk' : Kap F t' κ') (integ : ∀ g, IsAdelicFamily g → Wh g ∈ s.O)
    (u : ∀ g, IsAdelicFamily g → WhittakerCosetSum 1 Wh κ g 1 ∈ s.O)
    (nz : ∃ g, IsAdelicFamily g ∧ s.val (WhittakerCosetSum 1 Wh κ g 1) ≠ 0)
    (eig : ∀ x ∉ F.T, s.relates (eigenvalue F w r x) (a x))
    (cmp : Compares s F T Wh κ κ') : Realizes (r+2) a F.T := by
  have cg := whittakerSumInvariance_of purityMain_kf localAlgebraFacts_holds k K L F r hF hl w Wh
  obtain ⟨_,ei,_,N,i⟩ := cg t κ hw h hk 1 (.inl rfl)
  obtain ⟨_,_,_,M,j⟩ := cg t' κ' hw h hk' _ (.inr rfl)
  have cy1 : cy (r+2) K ≠ 1 := fun e => by
    simpa [e] using ConverseTheoremMatrixIdentities.cy_val_apply_eq_ite_finRotate
      (K := K) (0 : Fin (r+2)) 0
  simp only [ite_true,ite_eq_right cy1] at i j
  have mo {l : ℕ} {γ : GL (Fin (r+2)) K} (e : l ≤ N+M+1) (d : Deep F (N+M+1) γ) :
      Deep F l γ := fun z hz => HeckeRootBoundMain.cong_mono (hF.2.1 z) (by exact_mod_cast e) (d z hz)
  have := hF.1.1
  refine MirabolicPair.form hF hl ⟨
    fun g => s.val (WhittakerCosetSum 1 Wh κ g 1),
    fun g => s.val (WhittakerCosetSum (cy (r+2) K) Wh κ' g 1),
    N+M+1,Nat.succ_pos _,T,?_,?_,?_,?_,?_,nz,?_⟩
  · intro b g d hg
    exact congrArg _ (i _ g (mo (by omega) d) hg fun j => by
      simp [ConverseTheoremMatrixIdentities.col_val,ConverseTheoremMatrixIdentities.ex])
  · intro γ g d hg z
    exact congrArg _ (j γ g (mo (by omega) d) hg z)
  · intro g hg
    exact (cmp.approx hF hw h hk hk' integ hg).2.2
  · intro g _
    exact congrArg _ (series_eq_of_eq_outside h _ _ (g := Cv.off F g) (g' := g)
      (fun x hx => by simp [Cv.off,hx]) 1)
  · intro g y hg hy
    exact congrArg s.val (by rw [series_mul_right_eq_mul hF _ _ hg (c := 1)
      (fun g hg => by rw [h.2.2.1 g y hg hy,one_mul]),one_mul])
  · intro x hx
    apply Specialization.hecke (φ := fun g => WhittakerCosetSum 1 Wh κ g 1) hF.1.2.1
      (fun g hg => ⟨u g hg,rfl⟩) _ (eig x hx)
    exact (ei x hx 1 (ad_K fun _ => one_mem _)).2 1

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Compares.realizes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
