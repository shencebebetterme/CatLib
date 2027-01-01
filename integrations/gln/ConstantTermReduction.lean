/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:08:16 +08:00
-/
import integrations.gln.HeckeTranslates

/-! # Reduction of parabolic constant terms away from the residual characteristic

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). The conjugation estimate from
AutomorphicForms/CuspFormsGLn/Part04.lean works uniformly for every
invariant function of the same level. We use a single finite average
at each adelic point with a denominator prime to ℓ.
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


abbrev FormProbe (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type) [Field k] [Field K] [Algebra k K]
    (n : ℕ) := Probe (ZMod ℓ) (Fam k K n) IsAdelicFamily

def liftForm (u : Fam k K n → ZMod ℓ) (g : Fam k K n) : ℂ := (u g).val

omit [Fact ℓ.Prime] in
theorem lift_level {u : Fam k K n → ZMod ℓ} (h : IsLeftRightInvariantOfLevel ⊤ N u) :
    IsLeftRightInvariantOfLevel ⊤ N (liftForm u) :=
  ⟨h.1,fun g hg γ eq h' e => congrArg (fun x : ZMod ℓ => (x.val : ℂ)) (h.2 g hg γ eq h' e)⟩

variable [Finite k] (f : B.IsFunField k K) (q : (Nat.card k : ZMod ℓ) ≠ 0)

include f q in
theorem constant_probe (N : B.HDiv k K) (j : ℕ) (g : Fam k K n) :
    ∃ L : FormProbe ℓ k K n, IsAdelicFamily g → ∀ (u : Fam k K n → ℂ)
      (w : Fam k K n → ZMod ℓ), IsLeftRightInvariantOfLevel ⊤ N u →
      (∀ x, IsAdelicFamily x → RationalResidue (u x) (w x)) →
      RationalResidue (ct j u g) (L.eval w) := by
  by_cases t : IsAdelicFamily g ∧ 0 ≤ N
  swap
  · exact ⟨⟨0,fun _ => rfl⟩,fun a _ _ h => (t ⟨a,h.1⟩).elim⟩
  obtain ⟨hg,hN⟩ := t
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  have hb := base_holds k K f
  obtain ⟨v⟩ := nonempty_places_of_isFunField f hb
  obtain ⟨M,l,_,b⟩ := exists_level_conj_mem hb hN hg
  obtain ⟨R,r,c⟩ := representatives f q (-M)
  let I := Fin n × Fin n
  let _ : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  let a (i : I → R) := uj j (fun p => (i p).val) * g
  have h (i : I → R) : IsAdelicFamily (a i) :=
    ad_mul (isAdelicFamily_unipotent_of_adelic hb ((isFiniteTransversal_of_isRep r).1 i)) hg
  let L : FormProbe ℓ k K n := {
    eval := ((R.card : ZMod ℓ)⁻¹ ^ Fintype.card I) •
      ∑ i : I → R, (LinearMap.proj (R := ZMod ℓ) (φ := fun _ => ZMod ℓ) (a i))
    congr := by
      intro w z e
      simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.proj_apply]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => e _ (h i)) }
  refine ⟨L,fun _ u w hu hw => ?_⟩
  have hD : HasDivisorLevel (-M) (fun x => u (uj j x * g)) := by
    intro x y z hx hz
    have t := hu.2 _ (ad_mul (isAdelicFamily_unipotent_of_adelic (j := j) hb hx) hg)
      (uj j (cV y) v) trivial _ (b _ (kn_uj_of_inV_neg (j := j) (hN.trans l) hb.1 hz))
    refine Eq.trans (congrArg u ?_) t
    rw [add_comm x,uj_add₂,uj_add₂]
    change _ = uj j (cV y) * _ * _
    group
  have e := average_eq_mean_representatives (exists_isRep_of_isGlobalCharacterFrame fr) hD r
  change ct j u g = _ at e
  have cr : (R.card : ZMod ℓ) ≠ 0 := by simpa using c
  rw [e,div_eq_mul_inv,← inv_pow,mul_comm]
  simp only [L,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.proj_apply,smul_eq_mul]
  apply ((RationalResidue.inv_nat cr).pow (Fintype.card I)).mul
  exact RationalResidue.sum (f := u ∘ a) (g := w ∘ a) Finset.univ fun i _ => hw _ (h i)

def average (N : B.HDiv k K) (j : ℕ) (g : Fam k K n) : FormProbe ℓ k K n :=
  (constant_probe f q N j g).choose

include f q in
theorem average_residue {u : Fam k K n → ℂ} {w : Fam k K n → ZMod ℓ}
    (hu : IsLeftRightInvariantOfLevel ⊤ N u)
    (h : ∀ x, IsAdelicFamily x → RationalResidue (u x) (w x))
    (j : ℕ) {g} (hg : IsAdelicFamily g) :
    RationalResidue (ct j u g) ((average f q N j g).eval w) :=
  (constant_probe f q N j g).choose_spec hg u w hu h

end Modular

open Lean in
run_cmd do
  for name in [``Modular.constant_probe, ``Modular.average_residue] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
