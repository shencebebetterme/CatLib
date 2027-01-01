/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:45:17 +08:00
-/
import integrations.gln.IntegralSchur

/-! # All values of a normalized spherical vector lie in the coefficient ring

Apply Iwasawa decomposition and GLN's local Shintani formula
one place at a time. Only finitely many changes contribute.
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

variable {O : Subring L}

def LaurentData (O : Subring L) (F : AdditiveCharacterFrame k K L) (w : Sat k K L) : Prop :=
  (∀ x, F.ψ x ∈ O) ∧ F.sq ∈ O ∧ F.sq⁻¹ ∈ O ∧
    ∀ V ∉ F.T, (∀ x ∈ w V, x ∈ O) ∧ (w V).prod⁻¹ ∈ O

theorem zpower_mem {x : L} (a : x ∈ O) (b : x⁻¹ ∈ O) (m : ℤ) : x^m ∈ O := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using O.pow_mem a n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast,← inv_pow]
    exact O.pow_mem b _

theorem LaurentData.spherical (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (D : LaurentData O F w) (g) (hg : IsAdelicFamily g) : Wh g ∈ O := by
  let z (x : P k K) (i : Fin (r+2)) : ℤ := i.val * F.D x
  let b : Fam k K (r+2) := fun x => Lo.pw (F.pi x) (z x)
  have hb : IsAdelicFamily b := isAdelicFamily_tp_of_units F.pi
    (fun i : Fin (r+2) => ((i : ℕ) : ℤ) • F.D)
  have w1 : Wh b = 1 := h.2.2.2.2
  have claim (S : Finset (P k K)) (g : Fam k K (r+2)) (hg : IsAdelicFamily g)
      (H : ∀ x ∉ S, (b x)⁻¹ * g x ∈ Kx _ x) : Wh g ∈ O := by
    induction S using Finset.induction_on generalizing g with
    | empty =>
      have e := h.2.2.1 b (b⁻¹*g) hb
        (KN_zero_iff_forall_mem_Kx.mpr fun x => H x (by simp))
      rw [mul_inv_cancel_left,w1] at e
      rw [e]; exact O.one_mem
    | @insert x S _ ih =>
      let g' : Fam k K (r+2) := Function.update g x (b x)
      have m : IsAdelicFamily g' := (hg.insert x).subset fun y a => by
        by_cases e : y = x
        · exact .inl e
        · exact .inr (fun l => a (by simpa [g',e] using l))
      have ig : Wh g' ∈ O := ih g' m fun y hy => by
        by_cases e : y = x
        · simp [g',e]
        · simpa [g',e] using H y (by simp [e,hy])
      by_cases t : x ∈ F.T
      · rw [sph_congr h (g' := g') (fun y hy => by
          simp [g',(ne_of_mem_of_not_mem t hy).symm])]
        exact ig
      obtain ⟨_,ψ,fr,_⟩ := frame hF (kG1 purityMain_kf) x
      obtain ⟨u,a,v,hv,hu,e⟩ := (localAlgebraFacts_holds.1 K x.1 (F.pi x) L ψ (r+2) fr (g x)).1
      let c := a - z x
      have eq : g = Pi.mulSingle x u * (g' * Pi.mulSingle x (Lo.pw (F.pi x) c)) *
          Pi.mulSingle x v := by
        funext y
        by_cases d : y = x
        · subst y
          simp only [Pi.mul_apply,Pi.mulSingle_eq_same,g',Function.update_self,b,
            ← uniformizerDiagonal_add,c,show z x + (a - z x) = a by abel]
          exact e
        · simp [g',d]
      obtain ⟨σ,hs,is⟩ := schur_mem (weightsAdmissible hw t).1
        (weightsAdmissible hw t).2 (D.2.2.2 x t).1 (D.2.2.2 x t).2
      have t₁ := ad_mul m (ad_single x (Lo.pw (F.pi x) c))
      rw [eq,sph_rk h x _ (ad_mul (ad_single x u) t₁) v hv,
        spherical_mulSingle_unipotent_mul h t u _ hu t₁,
        sph_sh purityMain_kf localAlgebraFacts_holds hF hw h t hs m
          (c := 0) (by simp [g',b,z]) c]
      exact O.mul_mem (D.1 _) (O.mul_mem (O.mul_mem
        (zpower_mem (O.pow_mem D.2.1 _) (by rw [← inv_pow];exact O.pow_mem D.2.2.1 _) _)
        (is c)) ig)
  exact claim (hg.union hb).toFinset g hg fun x hx =>
    mul_mem (inv_mem (by_contra fun w => hx ((hg.union hb).mem_toFinset.mpr (.inr w))))
      (by_contra fun w => hx ((hg.union hb).mem_toFinset.mpr (.inl w)))

end Modular

open Lean in
run_cmd do
  for name in [``Modular.LaurentData.spherical] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
