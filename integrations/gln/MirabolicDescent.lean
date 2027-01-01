/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:36:48 +08:00
-/
import integrations.gln.WeakMatching
import AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CentralCharacter
import AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Approximation

/-! # Descent from two mirabolic functions with arbitrary coefficients

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/ConverseTheorem/
CentralCharacter.lean. The two functions need only to agree
on the approximation set and the first Hecke equation for one of them.
The approximation field and the field of values are independent.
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

/-- The two test functions can have coefficients unrelated to those
of the auxiliary frame. We only use the latter for approximation. -/
structure MirabolicPair (F : AdditiveCharacterFrame k K L) (r : ℕ) (a : P k K → E) where
  u : Fam k K (r+2) → E
  v : Fam k K (r+2) → E
  level : ℕ
  positive : 0 < level
  places : Finset (P k K)
  left : ∀ s g, Deep F level (Cv.col s) → IsAdelicFamily g →
    u (cst (Cv.col s) * g) = u g
  right : ∀ (γ : GL (Fin (r+2)) K) g, Deep F level γ → IsAdelicFamily g →
    (∀ j : Fin (r+1), γ.val j.castSucc (Fin.last _) = 0) → v (cst γ * g) = v g
  agree : ∀ g, Good F places g → u g = v g
  outside : ∀ g, IsAdelicFamily g → u (Cv.off F g) = u g
  integral : ∀ g t, IsAdelicFamily g → IsInPrincipalCongruenceLevel 0 t → u (g*t) = u g
  nonzero : ∃ g, IsAdelicFamily g ∧ u g ≠ 0
  eigen : ∀ x ∉ F.T, HeckeAt u x 1 (a x)

variable (hF : F.IsAdmissibleAdditiveCharacterFrame) (hl : Nonempty (L ≃+* ℂ))

include hF hl in
theorem MirabolicPair.deep (b : MirabolicPair F r a)
    (γ : GL (Fin (r+2)) K) (g : Fam k K (r+2))
    (d : Deep F b.level γ) (h : IsAdelicFamily g) : b.u (cst γ * g) = b.u g := by
  have := hF.1.1
  have ac := RayClassCharacters.ad_cst (k := r+2) (base_holds k K hF.1.2.1)
  obtain ⟨s,t,q,f,j,l,z,e,w,y⟩ :=
    w67_of purityMain_kf k K L F r hF hl b.level b.places γ g b.positive d h
  rw [← b.left t _ j (ad_mul (ac γ) h),← b.left s g f h,b.agree _ w,
    ← b.right q _ l (ad_mul (ac _) h) z,← mul_assoc,← mul_assoc]
  exact (b.agree _ y).trans (by rw [e]; rfl)

def Realizes (r : ℕ) (a : P k K → E) (Z : Finset (P k K)) : Prop :=
  ∃ (N : B.HDiv k K) (f : Fam k K r → E), IsLeftRightInvariantOfLevel ⊤ N f ∧
    (∃ g, IsAdelicFamily g ∧ f g ≠ 0) ∧ ∀ x ∉ Z, HeckeAt f x 1 (a x)

include hF hl in
theorem MirabolicPair.form (b : MirabolicPair F r a) : Realizes (r+2) a F.T := by
  have := hF.1.1
  have ac := RayClassCharacters.ad_cst (k := r+2) (base_holds k K hF.1.2.1)
  choose γ hγ using fun g =>
    ((kG1 purityMain_kf k K L _ _ _ _ (r+2) hF.1).2 F.T).2 g b.level
  have df (g δ) (hg : IsAdelicFamily g) (d : ∀ z ∈ F.T, Cong z b.level (δ * g z)) :
      b.u (cst (γ g) * g) = b.u (cst δ * g) := by
    rw [← b.deep hF hl (γ g * δ⁻¹) _ (fun z hz => by
      simpa [mul_assoc] using cong_mul (hγ g z hz) (cong_inv (d z hz))) (ad_mul (ac δ) hg)]
    congr 1
    funext V
    simp [cst,mul_assoc]
  refine ⟨b.level • fD F.T,fun g => b.u (cst (γ g) * g),⟨?_,?_⟩,?_,?_⟩
  · intro x
    rw [nsmul_reducedDivisor_apply]
    split <;> simp
  · intro g hg δ _ t ht
    have right (y) (hy : IsAdelicFamily y) :
        b.u (cst (γ (y*t)) * (y*t)) = b.u (cst (γ y) * y) := by
      rw [df _ (γ y) (ad_mul hy (ad_K fun V => (ht V).1)) (fun z hz => by
        simpa [mul_assoc] using cong_mul (hγ y z hz)
          (by simpa only [nsmul_reducedDivisor_apply,ite_eq_left hz] using ht z)),← mul_assoc]
      exact b.integral _ _ (ad_mul (ac _) hy) (KN_zero_iff_forall_mem_Kx.2 fun V => (ht V).1)
    dsimp only
    rw [right _ (ad_mul (ac δ) hg),df g (γ (cst δ * g) * δ) hg
      (fun z hz => mul_assoc _ δ _ ▸ hγ _ z hz),← mul_assoc]
    rfl
  · obtain ⟨g,hg,nz⟩ := b.nonzero
    have a : IsAdelicFamily (Cv.off F g) := hg.subset fun V h z =>
      h (by unfold Cv.off; split_ifs; exacts [one_mem _,z])
    refine ⟨_,a,?_⟩
    dsimp only
    rw [df _ 1 a (fun z hz => by simpa [Cv.off,hz] using cong_one z b.level),
      show cst (1 : GL (Fin (r+2)) K) = (1 : Fam k K (r+2)) from rfl,one_mul,b.outside g hg]
    exact nz
  · intro x hx t ht g hg
    rw [← b.eigen x hx t ht _ (ad_mul (ac _) hg)]
    refine finsum_congr fun c => finsum_congr fun _ => ?_
    rw [mul_assoc]
    exact df _ (γ g) (ad_mul hg (ad_single _ _))
      fun z hz => by simpa [ne_of_mem_of_not_mem hz hx] using hγ g z hz

end Modular

open Lean in
run_cmd do
  for name in [``Modular.MirabolicPair.deep, ``Modular.MirabolicPair.form] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
