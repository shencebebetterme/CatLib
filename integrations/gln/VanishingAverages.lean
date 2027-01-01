/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:10:50 +08:00
-/
import integrations.gln.ConstantTermReduction

/-! # Modular cuspidality from the reduced averages

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We adapt the test by finite sums from
AutomorphicForms/CuspFormsGLn/Part04.lean to the coefficient prime.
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

variable [Finite k] (f : B.IsFunField k K) (q : (Nat.card k : ZMod ℓ) ≠ 0)

variable {u : Fam k K n → ZMod ℓ}

include f q in
theorem average_lift (h : IsLeftRightInvariantOfLevel ⊤ N u) (j : ℕ) {g}
    (hg : IsAdelicFamily g) :
    RationalResidue (ct j (liftForm u) g) ((average f q N j g).eval u) :=
  average_residue f q (lift_level h) (fun x _ => RationalResidue.lift (u x)) j hg

include f q in
theorem cusp_of_averages (h : IsLeftRightInvariantOfLevel ⊤ N u)
    (a : ∀ j, 0 < j → j < n → ∀ g, IsAdelicFamily g → (average f q N j g).eval u = 0) :
    IsCuspFormWithoutCentralCharacter N u := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  have hb := base_holds k K f
  obtain ⟨v⟩ := nonempty_places_of_isFunField f hb
  refine ⟨h.1,fun g hg γ => ?_,fun g h' hg hh => ?_,fun j p r g hg => ?_⟩
  · simpa only [mul_one] using h.2 g hg γ trivial 1 fun V => cong_one₂ V _
  · simpa only [show (cst 1 : Fam k K n) = 1 from rfl,one_mul] using
      h.2 g hg 1 trivial h' hh
  let I := Fin n × Fin n
  let b := fun x => liftForm u (uj j x * g)
  have level : IsInvariantModDivisorAndRational b :=
    sm_apply_uj_mul hb v (au_Nk_of_le le_top (lift_level h)) hg
  have c : HasAdelicAverage b (ct j (liftForm u) g) :=
    ((adelicFourier_mean_holds k K ℂ gen K₀ om ψ n fr I b level).1 _).mpr rfl
  obtain ⟨D,w⟩ := c
  refine ⟨D,fun D' le R rR ν hr => ?_⟩
  have cz := average_lift f q h j hg
  rw [a j p r g hg] at cz
  have z := ((RationalResidue.nat (ℓ := ℓ) R.card).pow (Fintype.card I)).mul cz
  have sums : (∑ x : I → R, b fun i => (x i).val) =
      (R.card : ℂ) ^ Fintype.card I * ct j (liftForm u) g :=
    (Finset.sum_congr (by ext; simp) (fun _ _ => rfl)).trans (w D' le R rR)
  rw [mul_zero,← sums] at z
  refine RationalResidue.unique ?_ z
  refine RationalResidue.sum (ℓ := ℓ) (f := fun x : I → R => b (fun i => (x i).val))
    (g := fun x => u (ν x * g)) Finset.univ ?_
  intro x _
  have e : ν x = uj j fun i => (x i).val := by
    funext W
    ext i l
    exact (hr x W i l).trans (un_uj_self (j := j) (fun m => (x m).val) W i l).symm
  rw [e]
  exact RationalResidue.lift (u (uj j (fun i => (x i).val) * g))

end Modular

open Lean in
run_cmd do
  for name in [``Modular.average_lift, ``Modular.cusp_of_averages] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
