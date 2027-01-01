/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:01:09 +08:00
-/
import integrations.gln.WeilConjugators

/-! # Multiplication and conjugation of positive-degree transports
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

def step (A : ThreePointSystem ℓ p k V ρ) (g : geometric k) (m : ℕ) : absolute k :=
  includeGeo k g * A.lift^m

theorem product_step (g h : geometric k) (i j : ℕ) :
    ∃ a : geometric k, step A g i * step A h j = step A a (i+j) ∧
      A.transport g i * A.transport h j = A.transport a (i+j) := by
  obtain ⟨b,e⟩ := (geometric_normal k).conj_mem (includeGeo k h) ⟨h,rfl⟩ (step A g i)
  refine ⟨b*g,?_,?_⟩
  · change step A g i * (includeGeo k h * A.lift^j) =
      includeGeo k (b*g) * A.lift^(i+j)
    rw [map_mul,e,pow_add,mul_assoc _ (includeGeo k g),← mul_assoc (includeGeo k g)]
    change _ = (_ * _ * _) * (step A g i * _)
    group
  have t : A.transport g i * ρ.toHomUnits h = ρ.toHomUnits b * A.transport g i :=
    Units.ext (A.transports g i h b e)
  change _ * (ρ.toHomUnits h * A.unit.unit^j) = ρ.toHomUnits (b*g) * A.unit.unit^(i+j)
  rw [← mul_assoc,t,map_mul,pow_add]
  unfold ThreePointSystem.transport
  simp only [mul_assoc]

theorem transport_conjugate {a z : geometric k} (i : ℕ) (u : ρ z = 1)
    (t : step A h m = includeGeo k z * (step A a i * step A g m * (step A a i)⁻¹)) :
    A.transport h m = A.transport a i * A.transport g m * (A.transport a i)⁻¹ := by
  obtain ⟨b,e,d⟩ := product_step A h a m i
  obtain ⟨c,f,l⟩ := product_step A a g i m
  have r : step A b (m+i) = includeGeo k z * step A c (i+m) := by
    rw [← e,← f,t,mul_assoc,inv_mul_cancel_right]
  have v : b = z*c := by
    apply includeGeo_injective k
    apply mul_right_cancel (b := A.lift ^ (m+i))
    rw [map_mul,mul_assoc]
    rwa [add_comm i m] at r
  apply mul_right_cancel (b := A.transport a i)
  rw [inv_mul_cancel_right,d,l,v,add_comm i m]
  apply Units.ext
  simp only [ThreePointSystem.transport,map_mul,Units.val_mul,
    MonoidHom.coe_toHomUnits,u,one_mul]

theorem inert_conjugate [CharP k p] (ne : ℓ ≠ p) (hm : 0 < m) (b : absolute k)
    (t : step A h m * (b * step A g m * b⁻¹)⁻¹ ∈ InertiaOff₂ (Tripod.cuts k)) :
    ∃ T : (End (SeriesClosure ℓ) V)ˣ,
      A.transport h m = T * A.transport g m * T⁻¹ := by
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨z,v,e⟩ := Tripod.off_inert ne t
  obtain ⟨i,a,r⟩ := conjugator A g hm b
  refine ⟨A.transport a i,transport_conjugate A i (A.outside z v) ?_⟩
  change b * step A g m * b⁻¹ = step A a i * step A g m * (step A a i)⁻¹ at r
  rw [e,← r,inv_mul_cancel_right]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.product_step, ``Modular.transport_conjugate, ``Modular.inert_conjugate] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
