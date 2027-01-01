/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:06:45 +08:00
-/
import integrations.gln.ModularAutomorphy
import integrations.gln.SameDegreeDensity
import AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Main
import AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
import AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.ZetaMoebius
import AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
import AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part02
import AnabelianGeometry.Foundations.LFunctions.GodementJacquet.HeckeEigenvalues
import CatLib.FusionCategory.Frobenius.Deformation.ScalarColumns

/-! # Finite translation formulas for the spherical operators

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We retain the lengths in the
translation formula of AutomorphicForms/CuspidalSupport/EigenvalueSplitting.lean.
The level calculation uses the right translation argument of
AutomorphicForms/Twists/FiniteDoubleCosets.lean.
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

variable {v : P k K} {t : Kˣ}

theorem hecke_translates [Finite k] (f : B.IsFunField k K) (ht : B.IsUnif v (t : K))
    (n j : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (w : D → Fam k K n),
      (∀ i, IsAdelicFamily (w i) ∧ IsDeg (w i) ((j : ℤ) * v.deg)) ∧
      ∀ (A : Type) [Field A] (u : Fam k K n → A) (g : Fam k K n),
        IntegralCosetSum v t j u g = ∑ i, u (g * w i) := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  obtain ⟨_,ψ',b,_⟩ := (cuspFormsGLn_auxiliary_holds k K ℂ gen K₀ om ψ 0 fr).1 v t ht
  have s := (finite_cosets_length_and_inv_length (k := n) Lo.zMu_holds b j).1
  refine ⟨s.toFinset,inferInstance,fun i => PlaceInclusionGL n v (Quotient.out i.val),fun i =>
    ⟨isAdelicFamily_placeInclusionGL _,isDeg_placeInclusionGL ht (s.mem_toFinset.mp i.property).2⟩,?_⟩
  intro A _ u g
  rw [Finset.sum_coe_sort s.toFinset (fun c => u (g * PlaceInclusionGL n v c.out))]
  exact finsum_mem_eq_finite_toFinset_sum _ s

theorem hecke_residue [Finite k] (f : B.IsFunField k K) (ht : B.IsUnif v (t : K))
    {u : Fam k K n → ℂ} {w : Fam k K n → ZMod ℓ}
    (h : ∀ x, IsAdelicFamily x → RationalResidue (u x) (w x))
    {g} (hg : IsAdelicFamily g) (j : ℕ) :
    RationalResidue (IntegralCosetSum v t j u g) (IntegralCosetSum v t j w g) := by
  obtain ⟨D,_,a,p,q⟩ := hecke_translates f ht n j
  rw [q,q]
  exact RationalResidue.sum _ fun i _ => h _ (ad_mul hg (p i).1)

theorem hecke_zero (h : IsLeftRightInvariantOfLevel ⊤ N φ) (e : N v = 0)
    (t : Kˣ) {g} (hg : IsAdelicFamily g) : IntegralCosetSum v t 0 φ g = φ g := by
  let A := Lo.IntegralGeneralLinearSubgroup v.1 n
  let c₀ : GL (Fin n) K ⧸ A := QuotientGroup.mk 1
  have single (c : GL (Fin n) K ⧸ A) : Lo.Len v.1 t c.out 0 ↔ c = c₀ := by
    have u : (QuotientGroup.mk c.out : GL (Fin n) K ⧸ A) = c := Quotient.out_eq _
    have r : c₀ = QuotientGroup.mk c.out ↔ c.out ∈ A := by
      rw [show c₀ = QuotientGroup.mk (1 : GL (Fin n) K) from rfl,QuotientGroup.eq,
        inv_one,one_mul]
    rw [u] at r
    rw [Cv.GodementJacquetCoefficient.len_zero,eq_comm (a := c)]
    exact r.symm
  change (∑ᶠ (c : GL (Fin n) K ⧸ A) (_ : Lo.Len v.1 t c.out 0),
    φ (g * PlaceInclusionGL n v c.out)) = _
  rw [finsum_eq_single _ c₀ (fun c d => by simp [finsum_eq_if,single,d]),
    finsum_eq_if,ite_eq_left ((single c₀).mpr rfl)]
  have b := Cv.GodementJacquetCoefficient.len_zero.mp ((single c₀).mpr rfl)
  simpa using rightInvariant_comp_placeInclusionGL h e hg 1 _ b



theorem hecke_level (a : IsLeftRightInvariantOfLevel ⊤ N φ)
    (e : N v = 0) (t : Kˣ) (j : ℕ) :
    IsLeftRightInvariantOfLevel ⊤ N (IntegralCosetSum v t j φ) := by
  refine ⟨a.1,fun g hg γ _ h hh => ?_⟩
  have m := zn_eq_zn_one_of_mem_kg (rightInvariant_comp_placeInclusionGL a e hg) j
    (π := t) (u := h v) (hh v).1
  rw [zn_eq_zg_placeInclusionGL,← integralCosetSum_eq_local] at m
  refine Eq.trans ?_ m
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  let b := PlaceInclusionGL n v (h v)
  let z := PlaceInclusionGL n v (Quotient.out c)
  have x : IsInPrincipalCongruenceLevel N (Function.update h v (1 : GL (Fin n) K)) := by
    intro W
    by_cases l : W = v
    · subst W
      simpa using cong_one₂ v (N v)
    simpa [l] using hh W
  change φ (cst γ * g * h * z) = φ (g * b * z)
  rw [← a.2 _ (ad_mul (ad_mul hg (isAdelicFamily_placeInclusionGL _))
      (isAdelicFamily_placeInclusionGL _)) γ trivial _ x]
  congr 1
  funext W
  by_cases l : W = v
  · subst W
    simp [z,mul_assoc]
  simp [z,l]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.hecke_translates, ``Modular.hecke_residue, ``Modular.hecke_zero,
      ``Modular.hecke_level] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
