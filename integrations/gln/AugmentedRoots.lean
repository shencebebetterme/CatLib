/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:02:24 +08:00
-/
import integrations.gln.WeilTransports

/-! # Normalized geometric Frobenius roots on the Weil group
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

open External External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line

variable {p : ℕ} [Finite k] {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

open Rational
local notation "Fr" => External.Companion.frobenius
variable {m : ℕ}
variable (A : ThreePointSystem ℓ p k V ρ) {g h : geometric k} {i j : ℕ}

def reciprocal (A : ThreePointSystem ℓ p k V ρ) (g : geometric k) (m : ℕ) :
    End (SeriesClosure ℓ) V := ((A.transport g m)⁻¹).val

/-- Roots of geometric Frobenius after adding the inverse determinant. -/
def augmentedRoots (A : ThreePointSystem ℓ p k V ρ) (g : geometric k) (m : ℕ) :
    Multiset (SeriesClosure ℓ) :=
  LinearMap.det (ρ g) ::ₘ (reciprocal A g m).charpoly.roots

theorem augmented_card (g : geometric k) (m : ℕ) :
    (augmentedRoots A g m).card = finrank (SeriesClosure ℓ) V + 1 := by
  rw [augmentedRoots,Multiset.card_cons,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,LinearMap.charpoly_natDegree]

theorem transport_det (g : geometric k) (m : ℕ) :
    LinearMap.det (A.transport g m).val = LinearMap.det (ρ g) := by
  rw [ThreePointSystem.transport,Units.val_mul,Units.val_pow_eq_pow_val,
    MonoidHom.coe_toHomUnits,map_mul,map_pow]
  change _ * LinearMap.det A.S ^ m = _
  rw [A.normalized,one_pow,mul_one]

theorem augmented_prod (g : geometric k) (m : ℕ) :
    (augmentedRoots A g m).prod = 1 := by
  let b := Module.finBasis (SeriesClosure ℓ) V
  rw [augmentedRoots,Multiset.prod_cons,← LinearMap.charpoly_toMatrix _ b,
    ← Matrix.det_eq_prod_roots_charpoly,LinearMap.det_toMatrix,← transport_det A g m,
    reciprocal,← map_mul,Units.mul_inv,map_one]

theorem augmented_sum (g : geometric k) (m : ℕ) :
    (augmentedRoots A g m).sum = A.frobeniusTrace g m + LinearMap.det (ρ g) := by
  let b := Module.finBasis (SeriesClosure ℓ) V
  rw [augmentedRoots,Multiset.sum_cons,← LinearMap.charpoly_toMatrix _ b,
    ← Matrix.trace_eq_sum_roots_charpoly,← LinearMap.trace_eq_matrix_trace,add_comm]
  rfl

theorem augmented_eq {T : (End (SeriesClosure ℓ) V)ˣ}
    (u : A.transport h m = T * A.transport g m * T⁻¹) :
    augmentedRoots A h m = augmentedRoots A g m := by
  have e : LinearMap.det (ρ h) = LinearMap.det (ρ g) := by
    rw [← transport_det A h m,← transport_det A g m,u,Units.val_mul,Units.val_mul,
      map_mul,map_mul,mul_right_comm,← map_mul,Units.mul_inv,map_one,one_mul]
  rw [augmentedRoots,augmentedRoots,e]
  let b := Module.finBasis (SeriesClosure ℓ) V
  have r : reciprocal A h m = (T.val * reciprocal A g m) * (T⁻¹).val := by
    rw [reciprocal,u,mul_inv_rev,mul_inv_rev,inv_inv,Units.val_mul,Units.val_mul,mul_assoc]
    rfl
  rw [r,← LinearMap.charpoly_toMatrix _ b,LinearMap.toMatrix_mul,
    Matrix.charpoly_mul_comm,← LinearMap.toMatrix_mul,← mul_assoc,
    Units.inv_mul,one_mul,LinearMap.charpoly_toMatrix]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.augmented_card, ``Modular.transport_det, ``Modular.augmented_prod,
      ``Modular.augmented_sum, ``Modular.augmented_eq] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
