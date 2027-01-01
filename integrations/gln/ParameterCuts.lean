/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:41:33 +08:00
-/
import integrations.gln.SuccessiveReduction
import CatLib.FusionCategory.Frobenius.Deformation.CutCoefficients

/-! # Integral Satake parameters and their reductions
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

open Cv
variable {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)}
    {w : Sat k (RatFunc k) (PadicAlgCl ℓ)} {r : ℕ}
open Polynomial
local notation "ord" => seriesOrder ℓ
variable {A} (B : ArithmeticCuts A)

theorem roots_polynomial (g : geometric k) (m : ℕ) :
    (B.polynomial g m).map (seriesOrder ℓ).val.toRingHom =
      ((augmentedRoots A g m).map fun x => X - C x).prod := by
  rw [B.polynomial_val,transport_det,augmentedRoots,Multiset.map_cons,Multiset.prod_cons]
  exact congrArg (fun y => (X - C (LinearMap.det (ρ g))) * y)
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _))

theorem in_series_order {z : SeriesClosure ℓ} (a : z ∈ augmentedRoots A g m) :
    z ∈ seriesOrder ℓ := by
  obtain ⟨B⟩ := A.cuts
  have h : (B.polynomial g m).Monic :=
    (monic_X_sub_C _).mul (Matrix.charpoly_monic _)
  apply series_root ℓ h
  rw [roots_polynomial,IsRoot.def,eval_multiset_prod]
  apply Multiset.prod_eq_zero
  rw [Multiset.map_map]
  exact Multiset.mem_map.mpr ⟨z,a,by simp⟩

theorem Parameters.integral (b : Parameters A s w) (v : P k (RatFunc k)) :
    ∀ x ∈ w v, x ∈ s.order := by
  intro x h
  refine s.mem_order.mpr ⟨(b v).1 x h,?_⟩
  obtain ⟨g,_,e⟩ := (b v).2.2
  apply in_series_order (A := A) (g := g) (m := v.deg)
  rw [← e]
  exact Multiset.mem_map.mpr ⟨x,h,rfl⟩

def Specialization.entry (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (x : PadicAlgCl ℓ) : seriesOrder ℓ :=
  if h : x ∈ s.order then s.first ⟨x,h⟩ else 0

theorem Parameters.polynomial (b : Parameters A s w) (v : P k (RatFunc k))
    (h : (w v).map s.val = augmentedRoots A g v.deg) :
    ((w v).map fun x => X - C (s.entry x)).prod = B.polynomial g v.deg := by
  apply Polynomial.map_injective (seriesOrder ℓ).val.toRingHom Subtype.val_injective
  rw [roots_polynomial,← h,Polynomial.map_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  have e : (s.entry x : SeriesClosure ℓ) = s.val x := by
    rw [Specialization.entry,dite_eq_left (b.integral v x hx)]
    exact s.first_val _
  simp only [Function.comp_apply,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact congrArg (fun y => X - C y) e

end Modular

open Lean in
run_cmd do
  for name in [``Modular.roots_polynomial, ``Modular.in_series_order, ``Modular.Parameters.integral,
      ``Modular.Parameters.polynomial] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
