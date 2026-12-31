/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:54:58 +08:00
-/
import integrations.gln.FiniteBranchSet
import AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.InertiaFixedRoot
import AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.Main

/-! # A Kummer argument separating two places

If the units at one place were all units at a second, the valuation of a uniformizer of the first would determine the second valuation. Discreteness then forces the two places to coincide.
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

omit [Finite ka] in
theorem unit_separates (h : B.IsFunField ka K) {V W : P ka K} (ne : V ≠ W) :
    ∃ y : K, y ≠ 0 ∧ V.val.valuation y = 1 ∧ W.val.valuation y ≠ 1 := by
  by_contra! c
  obtain ⟨⟨t,d,e⟩,_⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K h V
  have a := B.Voc_unif_ne_zero V d
  have tn : t ≠ 0 := (Valuation.ne_zero_iff _).mp a
  have w (x : K) (hx : x ≠ 0) (n : ℤ) (b : V.val.valuation x = V.val.valuation t ^ n) :
      W.val.valuation x = W.val.valuation t ^ n := by
    have u := c (x / t ^ n) (div_ne_zero hx (zpow_ne_zero _ tn)) (by
      rw [map_div₀,map_zpow₀,b,div_self (zpow_ne_zero _ a)])
    rw [map_div₀,map_zpow₀] at u
    exact (div_eq_one_iff_eq (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr tn))).mp u
  have lt : W.val.valuation t < 1 := by
    have m := V.val.valuation.map_one_add_of_lt d.1
    have nz : 1 + t ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [m]; exact one_ne_zero)
    have le : W.val.valuation t ≤ 1 := by
      rw [show t = (1 + t) - 1 by ring]
      exact (W.val.valuation.map_sub _ _).trans (by rw [c _ nz m,map_one,max_self])
    apply lt_of_le_of_ne le
    intro eq
    apply W.property.2
    ext x
    rw [← W.val.valuation_le_one_iff]
    simp only [ValuationSubring.mem_top,iff_true]
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨n,b⟩ := e x hx
    rw [w _ hx n b,eq,one_zpow]
  apply ne
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n,b⟩ := e x hx
  rw [← V.val.valuation_le_one_iff,← W.val.valuation_le_one_iff,w _ hx n b,b,
    zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.mpr a) d.1,
    zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr tn)) lt]


omit [Finite ka] in
theorem unit_above {v : P ka K} {s : ClosureValuationSubring K} (e : below s = v.val) (a : K) :
    v.val.valuation a = 1 ↔ s.valuation (algebraMap K _ a) = 1 := by
  have he : v.val.valuation.IsEquiv (s.valuation.comap (algebraMap K (Cl K))) :=
    Valuation.isEquiv_of_val_le_one fun x => by
      rw [← e,ValuationSubring.valuation_le_one_iff,Valuation.comap_apply,
        ValuationSubring.valuation_le_one_iff]
      rfl
  simpa only [Valuation.comap_apply,map_one] using (he.eq_iff (r := a) (s := 1))

open InertiaGroupOfValuation
variable {m : ℕ}

theorem quotient_root {x : K} {y : Cl K} (e : y ^ m = algebraMap K _ x) (ny : y ≠ 0)
    (g : GK K) : (g y / y) ^ m = 1 := by
  rw [div_pow,← map_pow,e,AlgEquiv.commutes,div_self (by rw [← e]; exact pow_ne_zero _ ny)]

theorem unramified_root {x : K} {y : Cl K} (e : y ^ m = algebraMap K _ x)
    (s : ClosureValuationSubring K) (hm : s.valuation (m : Cl K) = 1)
    (u : s.valuation (algebraMap K _ x) = 1) (g : GK K) (h : InertAt g s) : g y = y := by
  have pos : m ≠ 0 := by intro eq; simp [eq] at hm
  have v : s.valuation y = 1 := (pow_eq_one_iff_of_nonneg zero_le pos).mp (by rw [← map_pow,e,u])
  have ny : y ≠ 0 := (Valuation.ne_zero_iff _).mp (v.trans_ne one_ne_zero)
  have k : s.valuation (g y / y - 1) < 1 := by
    rw [div_sub_one ny,map_div₀,v,div_one]
    exact h.2 y ((s.valuation_le_one_iff _).mp v.le)
  exact (div_eq_one_iff_eq ny).mp (root_eq hm (quotient_root e ny g) (one_pow _) k)

end Branch

open Lean in
run_cmd do
  for name in [``Branch.unit_separates, ``Branch.unit_above, ``Branch.quotient_root,
      ``Branch.unramified_root] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
