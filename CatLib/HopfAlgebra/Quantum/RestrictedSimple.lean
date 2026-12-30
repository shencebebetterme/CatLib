/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:01:25 +08:00
-/
module
public import CatLib.HopfAlgebra.Quantum.RestrictedCyclic
public import CatLib.HopfAlgebra.Quantum.RestrictedGap
public import CatLib.HopfAlgebra.Quantum.SmallGrading
public import CatLib.HopfAlgebra.Quantum.FrobeniusSimple

/-! # Restriction of a restricted simple module to the small quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.GradedHighest
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {a : ι → ℕ} {X : WeightModule D}

variable [Fintype ι]

omit [CharZero k] in
/-- Choose an occupied weight of maximal lowering height. A shift carrying
that weight to the top sends every other occupied weight outside the module. -/
private theorem lowest_component (hc : D.toCartanDatum.IsFiniteType)
    (below : ∀ j, ∃ n : ι → ℕ,
      X.p.degree j = (fun i => (a i : ℤ)) + ∑ i, displacement D .neg i (n i))
    {v : X.obj.V} (hv : v ≠ 0) :
    ∃ b, X.p.proj b v ≠ 0 ∧ ∀ j, X.p.degree j ≠ (fun i => (a i : ℤ)) →
      X.p.proj (X.p.degree j - ((fun i => (a i : ℤ)) - b)) v = 0 := by
  classical
  let A := fun i => (a i : ℤ)
  let C := D.toCartanDatum
  choose n hn using below
  let m := fun j i => (n j i : ℤ)
  have deg (j : X.Index) : X.p.degree j = A - C.toWeight (m j) := by
    rw [hn]
    funext i
    simp [A,C,m,Finset.sum_apply,displacement,CartanDatum.toWeight_apply,sub_eq_add_neg,
      Finset.sum_neg_distrib]
  have hne : (X.p.basis.repr v).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ X.p.basis.repr.injective).mpr hv)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ (fun j => ∑ i, m j i) hne
  refine ⟨X.p.degree j, ?_, fun r hr => ?_⟩
  · intro e
    have h := X.p.proj_repr (X.p.degree j) v j
    rw [e, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at h
    exact (Finsupp.mem_support_iff.mp hj) h.symm
  · apply X.p.basis.ext_elem
    intro t
    rw [WeightBasis.proj_repr, map_zero, Finsupp.zero_apply]
    split_ifs with e
    · by_contra ht
      have he : m t = m r + m j := by
        apply hc.toWeight_injective
        change X.p.degree t = X.p.degree r - (A - X.p.degree j) at e
        rw [deg, deg, deg, sub_sub_cancel] at e
        rw [CartanDatum.toWeight_add]
        exact sub_right_injective (e.trans (sub_add_eq_sub_sub A _ _).symm)
      have h := hmax t (Finsupp.mem_support_iff.mpr ht)
      simp only [he, Pi.add_apply, Finset.sum_add_distrib, add_le_iff_nonpos_left] at h
      have z : m r = 0 := by
        ext i
        have hi := Finset.single_le_sum (f := m r) (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
        exact le_antisymm (hi.trans h) (Int.natCast_nonneg _)
      exact hr (by rw [deg, z, CartanDatum.toWeight_zero, sub_zero])
    · rfl

variable {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
    [Simple X] {x : X.obj.V} (hx : GradedHighest a X x)
    (hc : D.toCartanDatum.IsFiniteType) (ha : ∀ i, a i < l)
local notation "A" => (fun i => (a i : ℤ))

include odd hl hp hedge hx hc ha

/-- Restricting to the ordinary generators preserves simplicity for
restricted highest weights. No basis theorem for the small algebra is needed. -/
theorem small_irreducible :
    Hopf.IsIrreducibleRep (X.obj.ρ.comp (small D).val) := by
  classical
  have hf := fun i => quantumFactorial_ne_zero_of_lt_order (hp i) odd hl (ha i)
  refine ⟨⟨x,0,hx.ne_zero⟩, fun W hW => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨b,hb,hmin⟩ := lowest_component hc (hx.degree_below hf) hne
  obtain ⟨r,hr,er⟩ := hx.small_top_of_gap odd hl hp hedge ha (hx.proj_dp_top hc hf ha) hb
  obtain ⟨t,ht,et⟩ := X.small_shift r hr (A - b)
  have e : X.obj.ρ t v = x := by
    apply X.p.basis.ext_elem
    intro j
    have hj := et v (X.p.degree j)
    have h' := X.p.proj_repr (X.p.degree j) (X.obj.ρ t v) j
    rw [ite_eq_left rfl, hj] at h'
    rw [← h']
    by_cases eq : X.p.degree j = A
    · rw [eq, sub_sub_cancel, er]
    · rw [hmin j eq, map_zero, map_zero, map_zero, Finsupp.zero_apply]
      exact (not_ne_iff.mp (fun hn => eq (hx.support j hn))).symm
  have ex : x ∈ W := e ▸ (show X.obj.ρ t v ∈ W from hW ⟨t,ht⟩ v hv)
  exact eq_top_iff.mpr fun y _ => by
    obtain ⟨z,hz,rfl⟩ := hx.small_cyclic odd hl hp hedge ha y
    exact hW ⟨z,hz⟩ x ex

omit odd hl hedge hx hc ha [Simple X] [CharZero k] [Fintype ι] in
theorem torus_period (X : WeightModule D) (i : ι) :
    X.obj.ρ (specialize D (torus D i)) ^ l = 1 := by
  apply X.p.basis.ext
  intro j
  have step (n : ℕ) : (X.obj.ρ (specialize D (torus D i)) ^ n) (X.p.basis j) =
      weight (D.param i) (n * X.p.degree j i) • X.p.basis j := by
    induction n with
    | zero => simp [weight_zero]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, X.p.toral j i,
        smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul]
  rw [step l, period_weight D hp, one_smul, Module.End.one_apply]

open Hopf
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Steinberg tensor representation is simple in both orders. -/
theorem steinberg_irreducible [IsAlgClosed k] {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {σ : UniversalEnvelopingAlgebra k (quotientLie D) →ₐ[k] Module.End k W}
    (hσ : IsIrreducibleRep σ) :
    let τ := σ.comp (frobeniusProjection D odd hl hp).toAlgHom
    IsIrreducibleRep (tensorRep X.obj.ρ τ) ∧ IsIrreducibleRep (tensorRep τ X.obj.ρ) := by
  have H := hx.small_irreducible odd hl hp hedge hc ha
  exact ⟨frobeniusTensor_irreducible D odd hl hp H hσ,
    frobeniusTensor_irreducible_swap D odd hl hp H hσ (torus_period hp X)⟩

end CatLib.QuantumGroup.Lusztig.GradedHighest
