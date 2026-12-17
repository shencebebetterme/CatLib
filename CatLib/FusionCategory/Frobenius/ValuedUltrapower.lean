/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:37:28 +08:00
-/
module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Ultrapowers of algebraically closed valued fields

The coordinatewise valuation ring on a field ultrapower is a valuation
ring. A polynomial over the ultrapower lifts coefficientwise, and a
nonzero coefficient of positive degree permits choosing roots almost
everywhere. No completeness assumption on the original field is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Filter Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι K : Type*} [Field K] (U : Ultrafilter ι)

abbrev Ultra (U : Ultrafilter ι) (K : Type*) := Germ (U : Filter ι) K

def quotient : (ι → K) →+* Ultra U K := Germ.coeRingHom _

theorem surj : Function.Surjective (quotient (K := K) U) := by
  intro z
  induction z using Germ.inductionOn with
  | _ x => exact ⟨x, rfl⟩

theorem quotient_eq {x y : ι → K} :
    quotient U x = quotient U y ↔ ∀ᶠ i in U, x i = y i := Germ.coe_eq

theorem quotient_zero {x : ι → K} :
    quotient U x = 0 ↔ ∀ᶠ i in U, x i = 0 := by rw [← map_zero (quotient U), quotient_eq]; rfl

def base : K →+* Ultra U K := (quotient U).comp (Pi.constRingHom ι K)

def ring (V : ValuationSubring K) : ValuationSubring (Ultra U K) where
  carrier := {x | Germ.LiftPred (· ∈ V) x}
  zero_mem' := Germ.liftPred_const V.zero_mem
  one_mem' := Germ.liftPred_const V.one_mem
  add_mem' := by
    intro x y
    obtain ⟨x, rfl⟩ := surj U x
    obtain ⟨y, rfl⟩ := surj U y
    change (∀ᶠ i in U, x i ∈ V) → (∀ᶠ i in U, y i ∈ V) → ∀ᶠ i in U, x i + y i ∈ V
    exact fun hx hy => (hx.and hy).mono fun i h => V.toSubring.add_mem h.1 h.2
  mul_mem' := by
    intro x y
    obtain ⟨x, rfl⟩ := surj U x
    obtain ⟨y, rfl⟩ := surj U y
    change (∀ᶠ i in U, x i ∈ V) → (∀ᶠ i in U, y i ∈ V) → ∀ᶠ i in U, x i * y i ∈ V
    exact fun hx hy => (hx.and hy).mono fun i h => V.toSubring.mul_mem h.1 h.2
  neg_mem' := by
    intro x
    obtain ⟨x, rfl⟩ := surj U x
    change (∀ᶠ i in U, x i ∈ V) → ∀ᶠ i in U, -x i ∈ V
    exact fun h => h.mono fun i hi => V.toSubring.neg_mem hi
  mem_or_inv_mem' := by
    intro x
    obtain ⟨x, rfl⟩ := surj U x
    change (∀ᶠ i in U, x i ∈ V) ∨ ∀ᶠ i in U, (x i)⁻¹ ∈ V
    exact Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => V.mem_or_inv_mem (x i))

theorem quotient_mem {V : ValuationSubring K} {x : ι → K} :
    quotient U x ∈ ring U V ↔ ∀ᶠ i in U, x i ∈ V := Iff.rfl

theorem base_mem {V : ValuationSubring K} {x : K} :
    base U x ∈ ring U V ↔ x ∈ V := Germ.liftPred_const_iff

theorem closed [IsAlgClosed K] : IsAlgClosed (Ultra U K) := by
  apply IsAlgClosed.of_exists_root
  intro f _ hf
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (quotient U) (surj U) f
  let n := (q.map (quotient U)).natDegree
  have hn : n ≠ 0 := hf.natDegree_pos.ne'
  have hc : quotient U (q.coeff n) ≠ 0 := by
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  let e (i : ι) := Pi.evalRingHom (fun _ : ι => K) i
  have hh : ∀ᶠ i in U, ∃ x, (q.map (e i)).eval x = 0 := by
    have h := Ultrafilter.eventually_not.mpr (mt (quotient_zero U).mpr hc)
    filter_upwards [h] with i hi
    apply IsAlgClosed.exists_root
    intro he
    have hz := coeff_eq_zero_of_degree_lt (p := q.map (e i)) (n := n)
      (he ▸ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : WithBot ℕ) < n))
    rw [coeff_map] at hz
    exact hi hz
  choose x hx using (show ∀ i, ∃ x, (∃ z, (q.map (e i)).eval z = 0) →
      (q.map (e i)).eval x = 0 from fun i => by
        by_cases h : ∃ z, (q.map (e i)).eval z = 0
        · exact ⟨h.choose, fun _ => h.choose_spec⟩
        · exact ⟨0, fun h' => (h h').elim⟩)
  refine ⟨quotient U x, ?_⟩
  rw [Polynomial.eval_map_apply]
  exact (quotient_zero U).mpr (hh.mono fun i hi => by
    change e i (q.eval x) = 0
    rw [← Polynomial.eval_map_apply]
    exact hx i hi)

end CatLib.Frobenius.ValuedDescent
