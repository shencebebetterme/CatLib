/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:22:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameValues
public import Mathlib.Algebra.Polynomial.OfFn

/-! # Coefficient bounds about a nonzero center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

variable {E : Type} [Field E] {V : ValuationSubring E} {t : E} {p m : ℕ}

open Polynomial

theorem integral_translate {P : E[X]} {c d : E} (m : c ∈ V)
    (h : ∀ j, d * (taylor c P).coeff j ∈ V) (j) :
    d * P.coeff j ∈ V := by
  let B := V.toSubring
  have u : C d * taylor c P ∈ lifts B.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_C_mul]
    exact ⟨⟨_,h j⟩,rfl⟩
  obtain ⟨Q,e⟩ := (mem_lifts _).mp u
  have eq := map_taylor Q (-(⟨c,m⟩ : B)) B.subtype
  rw [e,map_neg,Subring.subtype_apply,taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,
    taylor_zero] at eq
  rw [← coeff_C_mul,← eq,coeff_map]
  exact Subtype.property _

variable [Fact p.Prime] [CharP E p]

theorem Parameter.coefficients {B : Type} [CommRing B] (h : Parameter V t) (cop : p.Coprime m)
    (f : B →+* E) (grid : ∀ y, Value V t m (f y)) (a : Fin p → B) (c : B)
    (ct : f c ∈ V) (ok : ∑ i, (f (a i))^p * (t + (f c)^p)^i.val ∈ V) (i : Fin p) :
    scale t m p * (f (a i))^p ∈ V := by
  let u := (_root_.frobenius E p).comp f
  let P := ofFn p a
  have deg : P.natDegree < p := by
    by_cases e : P = 0
    · rw [e,natDegree_zero]; exact (Fact.out : p.Prime).pos
    exact (natDegree_lt_iff_degree_lt e).mpr (ofFn_degree_lt _)
  have eq (j : Fin p) : P.coeff j.val = a j := ofFn_coeff_eq_val_of_lt _ j.isLt
  have good : ((taylor c P).map u).eval t ∈ V := by
    rw [map_taylor,taylor_eval,eval_eq_sum_range' (natDegree_map_le.trans_lt deg),Finset.sum_range]
    simp only [coeff_map,eq]
    exact ok
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt
    (show (taylor c P).natDegree < p by rwa [natDegree_taylor])),Finset.sum_range] at good
  simp only [coeff_map] at good
  have bound : ∀ j, scale t m p * (taylor (u c) (P.map u)).coeff j ∈ V := by
    intro j
    rw [← map_taylor,coeff_map]
    by_cases le : j < p
    · exact h.bound cop (fun j => f ((taylor c P).coeff j.val)) (fun _ => grid _) good ⟨j,le⟩
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),map_zero,mul_zero]
    exact V.zero_mem
  have v := integral_translate (show u c ∈ V from V.pow_mem ct _) bound i.val
  rw [coeff_map,eq] at v
  exact v

end Axis

end CatLib.Frobenius.External.Companion.Specialization
