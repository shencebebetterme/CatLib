/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:56:32 +08:00
-/
import integrations.gln.KummerDirections

/-! # The kernel of the permutation action on the roots of a function

At a place where x is a unit, all m-th roots are unramified. If inertia has exponent dividing d in the permutation quotient, it fixes the d-th powers of all the roots.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

namespace Branch
open InertiaGroupOfValuation PuncturedLineFrobeniusOrbits
variable {m p : ℕ}

def kernel (m : ℕ) (x : K) : Subgroup (GK K) where
  carrier := {g | ∀ y : Cl K, y^m = algebraMap K _ x → g y = y}
  one_mem' _ _ := rfl
  mul_mem' {g h} u t y hy := by rw [AlgEquiv.mul_apply,t y hy,u y hy]
  inv_mem' {g} e y hy := by
    apply g.injective
    rw [← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,e y hy]

instance (m : ℕ) (x : K) : (kernel m x).Normal where
  conj_mem n b g y hy := by
    have d : (g⁻¹ y)^m = algebraMap K (Cl K) x := by
      rw [← map_pow,hy,AlgEquiv.commutes]
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,b _ d,← AlgEquiv.mul_apply,mul_inv_cancel,
      AlgEquiv.one_apply]

def level (hm : 0 < m) (x : K) : OpenNormalSubgroup (GK K) where
  toSubgroup := kernel m x
  isOpen' := by
    let S := Polynomial.nthRootsFinset m (algebraMap K (Cl K) x)
    have eq : (kernel m x : Set (GK K)) =
        ⋂ y ∈ (S : Set (Cl K)), {g : GK K | g y = y} := by
      ext g
      rw [Set.mem_iInter₂]
      simp only [mem_ofPred_eq,S,Finset.mem_coe,Polynomial.mem_nthRootsFinset hm]
      rfl
    change IsOpen (kernel m x : Set (GK K))
    rw [eq]
    exact S.finite_toSet.isOpen_biInter fun y _ =>
      isClosed_compl_iff.mp (InertiaClosedness.isClosed_eval y (· ≠ y))

variable {x : K} {y : Cl K} {s : ClosureValuationSubring K} {g : GK K}

theorem power_fixed (e : y ^ m = algebraMap K _ x) (ny : y ≠ 0)
    (h : InertAt g s) (a : s.valuation (m : Cl K) = 1)
    {d : ℕ} (b : g ^ d ∈ kernel m x) : g (y ^ d) = y ^ d := by
  have f : (g y / y)^d = 1 := by
    have t := Structure₂.pow_apply_eq_pow_mul_of_fixed (root_in a (quotient_root e ny g) h)
      (div_mul_cancel₀ _ ny).symm d
    apply mul_right_cancel₀ ny
    rw [← t,b _ e,one_mul]
  rw [map_pow,← (div_eq_one_iff_eq (pow_ne_zero d ny)),← div_pow,f]

omit [Finite ka] in
theorem inertial_unit (hp : p.Prime) [CharP K p] (cop : ¬ p ∣ m) {v : P ka K}
    (e : below s = v.val) (u : v.val.valuation x = 1) (h : InertAt g s) :
    g ∈ kernel m x := by
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  exact fun _ hy => unramified_root hy s
    (natCast_ne_zero_and_valuation_eq_one_of_not_dvd p hp s m cop).2 ((unit_above e _).mp u) g h

end Branch

open Lean in
run_cmd do
  for name in [``Branch.power_fixed, ``Branch.inertial_unit] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
