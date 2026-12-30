/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:21:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimensionWords
public import CatLib.HopfAlgebra.Quantum.SmallDimensionAction

/-! # Ordered simple-root monomials in the reduced small quantum group

Each simple node can occur once in either order, with any exponent strictly
below the common odd period. The independence proof first inserts lowering
strings, then raising strings. It does not use finite dimensionality of the
algebra, coprimality with the Cartan determinant, or a lower bound on the
prime divisors of the period.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι) (n : ℕ)
local notation "H" => Reduced D n

/-- Reduced ordinary generators of the positive and negative halves. -/
def smallRoot (s : Half) (i : ι) : H := reducedPower D n s i 1

theorem smallRoot_mem (s : Half) (i : ι) : smallRoot D n s i ∈ reducedSmall D n :=
  ⟨_,dp_one_mem_small D s i,rfl⟩

private theorem slide_torus {φ : H →ₗ[k] H}
    (h : ∀ i, SlidesRight φ (reducedTorus D n i)) (μ : ι →₀ ℤ) :
    SlidesRight φ (smallTorus D n μ : H) := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [smallTorus_zero, Subalgebra.coe_one]; exact .one
  | add μ ν a b => rw [smallTorus_add, Subalgebra.coe_mul]; exact a.mul b
  | single i a =>
    have one : SlidesRight φ (smallTorus D n (Finsupp.single i 1) : H) := by
      rw [smallTorus_single]
      exact h i
    have inv : SlidesRight φ (smallTorus D n (Finsupp.single i (-1)) : H) := by
      apply one.inverse <;>
        rw [← Subalgebra.coe_mul, ← smallTorus_add, ← Finsupp.single_add] <;> simp
    induction a with
    | zero => rw [Finsupp.single_zero, smallTorus_zero, Subalgebra.coe_one]; exact .one
    | succ a ha => rw [Finsupp.single_add, smallTorus_add, Subalgebra.coe_mul]; exact ha.mul one
    | pred a ha =>
      rw [sub_eq_add_neg, Finsupp.single_add, smallTorus_add, Subalgebra.coe_mul]
      exact ha.mul inv

variable {n} (odd : Odd n) (hn : 1 < n) (hp : ∀ i, IsPrimitiveRoot (D.param i) n)
local notation "E₀" => smallRoot D n Half.pos
local notation "F₀" => smallRoot D n Half.neg

include odd hn hp in
private theorem extract_neg (i : ι) (a : Fin n) :
    ∃ (φ : H →ₗ[k] H) (c : kˣ),
      (∀ b : Fin n, b ≤ a → φ (F₀ i ^ b.val) = if b = a then (c : k) • (1 : H) else 0) ∧
      (∀ j, i ≠ j → SlidesLeft φ (F₀ j)) ∧
      ∀ μ, SlidesRight φ (smallTorus D n μ : H) := by
  obtain ⟨v⟩ := exists_vacuum hp a.val
  have nz := quantumFactorial_ne_zero_of_lt_order (hp i) odd hn a.isLt
  refine ⟨v.removeNeg i, Units.mk0 _ nz, ?_, ?_, slide_torus D n (fun j => ?_)⟩
  · intro b h
    rw [smallRoot, reducedPower_one_pow, map_smul, v.removeNeg_power i b.val h]
    by_cases e : b = a
    · subst b; simp
    · rw [ite_eq_right (mt Fin.ext e), smul_zero, ite_eq_right e]
  · intro j h
    exact ⟨D.param j ^ (displacement D .pos i a.val j + (-a.val : ℤ)), v.removeNeg_neg h⟩
  · exact ⟨D.param j ^ (a.val : ℤ), v.removeNeg_torus i j⟩

include odd hn hp in
private theorem extract_pos (i : ι) (a : Fin n) :
    ∃ (φ : H →ₗ[k] H) (c : kˣ),
      (∀ b : Fin n, b ≤ a → φ (E₀ i ^ b.val) = if b = a then (c : k) • (1 : H) else 0) ∧
      (∀ j, SlidesLeft φ (F₀ j)) ∧ (∀ j, j ≠ i → SlidesRight φ (E₀ j)) ∧
      ∀ μ, SlidesRight φ (smallTorus D n μ : H) := by
  obtain ⟨v⟩ := exists_vacuum hp a.val
  have nz := quantumFactorial_ne_zero_of_lt_order (hp i) odd hn a.isLt
  refine ⟨v.removePos i, Units.mk0 _ nz, ?_, ?_, ?_, slide_torus D n (fun j => ?_)⟩
  · intro b h
    rw [smallRoot, reducedPower_one_pow, map_smul, v.removePos_power i b.val h]
    by_cases e : b = a
    · subst b; simp
    · rw [ite_eq_right (mt Fin.ext e), smul_zero, ite_eq_right e]
  · exact fun j => ⟨1,fun u => by rw [Units.val_one, one_smul]; exact v.removePos_neg i j u⟩
  · exact fun j h =>
      ⟨D.param j ^ (displacement D .neg i a.val j + a.val),v.removePos_pos h⟩
  · exact ⟨D.param j ^ (displacement D .neg i a.val j + a.val),v.removePos_torus i j⟩

variable [Fintype ι]
include odd hn hp

local notation "T" => smallTorusWord D n

private theorem independent_neg (w : List ι) (hw : w.Nodup) :
    LinearIndependent k (fun p : (Fin w.length → Fin n) × (ι → Fin n) =>
      reversePowers F₀ w p.1 * (T p.2 : H)) := by
  classical
  induction w with
  | nil =>
    have h := (smallTorusWord_independent D hp).map' (reducedSmall D n).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have j : Function.Injective (Prod.snd : (Fin 0 → Fin n) × (ι → Fin n) → ι → Fin n) :=
      fun _ _ e => Prod.ext (Subsingleton.elim _ _) e
    simpa [reversePowers, Function.comp_def] using h.comp _ j
  | cons i w ih =>
    obtain ⟨hi,hw⟩ := List.nodup_cons.mp hw
    let B := (Fin w.length → Fin n) × (ι → Fin n)
    have h := independent_insert_powers (n := n) (F₀ i)
      (fun q : B => reversePowers F₀ w q.1) (fun q => (T q.2 : H)) (ih hw)
      (fun a => by
        obtain ⟨φ,c,he,hl,hr⟩ := extract_neg D odd hn hp i a
        refine ⟨φ,c,he,?_,fun q => hr _⟩
        exact fun q => SlidesLeft.reversePowers w
          (fun j hj => hl j (by rintro rfl; contradiction)) _)
    let split : (Fin (i::w).length → Fin n) × (ι → Fin n) → Fin n × B :=
      fun p => (p.1 0, (fun j => p.1 j.succ), p.2)
    have inj : Function.Injective split := by
      intro p q e
      refine Prod.ext (funext fun j => ?_) (congrArg (fun z => z.2.2) e)
      exact Fin.cases (congrArg Prod.fst e) (fun j => congrArg (fun z => z.2.1 j) e) j
    simpa only [Function.comp_def, reversePowers_cons, split] using h.comp _ inj

/-- Independent ordered products for two arbitrary lists without repeated nodes. -/
theorem independent_simplePowers (u w : List ι) (hu : u.Nodup) (hw : w.Nodup) :
    LinearIndependent k
      (fun p : (Fin u.length → Fin n) × (Fin w.length → Fin n) × (ι → Fin n) =>
        reversePowers F₀ w p.2.1 * orderedPowers E₀ u p.1 * (T p.2.2 : H)) := by
  classical
  induction u with
  | nil =>
    let B := (Fin w.length → Fin n) × (ι → Fin n)
    have j : Function.Injective (Prod.snd : (Fin 0 → Fin n) × B → B) :=
      fun _ _ e => Prod.ext (Subsingleton.elim _ _) e
    simpa [orderedPowers, Function.comp_def] using (independent_neg D odd hn hp w hw).comp _ j
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp hu
    let B := (Fin u.length → Fin n) × (Fin w.length → Fin n) × (ι → Fin n)
    have prev : LinearIndependent k (fun p : B =>
        reversePowers F₀ w p.2.1 * (orderedPowers E₀ u p.1 * (T p.2.2 : H))) := by
      simpa only [mul_assoc] using ih hu
    have h := independent_insert_powers (n := n) (E₀ i)
      (fun q : B => reversePowers F₀ w q.2.1)
      (fun q => orderedPowers E₀ u q.1 * (T q.2.2 : H)) prev
      (fun a => by
        obtain ⟨φ,c,he,hl,hr,ht⟩ := extract_pos D odd hn hp i a
        refine ⟨φ,c,he,fun q => SlidesLeft.reversePowers w (fun j _ => hl j) _,?_⟩
        exact fun q => (SlidesRight.orderedPowers u
          (fun j hj => hr j (by rintro rfl; contradiction)) _).mul (ht _))
    let split : (Fin (i::u).length → Fin n) × (Fin w.length → Fin n) × (ι → Fin n) →
        Fin n × B := fun p => (p.1 0, (fun j => p.1 j.succ), p.2)
    have inj : Function.Injective split := by
      intro p q e
      refine Prod.ext (funext fun j => ?_) (congrArg (fun z => z.2.2) e)
      exact Fin.cases (congrArg Prod.fst e) (fun j => congrArg (fun z => z.2.1 j) e) j
    simpa only [Function.comp_def, orderedPowers_cons, split, mul_assoc] using h.comp _ inj

/-- The classical toral factor and one positive and one negative string per
simple node give an unconditional lower bound, even before finiteness. -/
theorem rank_reducedSmall_lower :
    (↑(n ^ (3 * Fintype.card ι)) : Cardinal) ≤ Module.rank k (reducedSmall D n) := by
  classical
  let w := List.ofFn (Fintype.equivFin ι).symm
  have hw : w.Nodup := List.nodup_ofFn.mpr (Fintype.equivFin ι).symm.injective
  have li := independent_simplePowers D odd hn hp w w hw hw
  let b := fun p : (Fin w.length → Fin n) × (Fin w.length → Fin n) × (ι → Fin n) =>
    reversePowers F₀ w p.2.1 * orderedPowers E₀ w p.1 * (T p.2.2 : H)
  have le : Submodule.span k (Set.range b) ≤ (reducedSmall D n).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine (reducedSmall D n).mul_mem ((reducedSmall D n).mul_mem ?_ ?_) (T p.2.2).property
    · apply Subalgebra.list_prod_mem
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
      exact pow_mem (smallRoot_mem D n .neg _) _
    · apply Subalgebra.list_prod_mem
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      exact pow_mem (smallRoot_mem D n .pos _) _
  have := Module.Finite.span_of_finite k (Set.finite_range b)
  refine le_trans (le_of_eq ?_) (Submodule.rank_mono le)
  rw [← Module.finrank_eq_rank, finrank_span_eq_card li, Fintype.card_prod, Fintype.card_prod]
  simp [w, show 3 * Fintype.card ι = Fintype.card ι + (Fintype.card ι + Fintype.card ι) by omega,
    pow_add]

theorem finrank_reducedSmall_lower [Module.Finite k (reducedSmall D n)] :
    n ^ (3 * Fintype.card ι) ≤ Module.finrank k (reducedSmall D n) := by
  have h := rank_reducedSmall_lower D odd hn hp
  rw [← Module.finrank_eq_rank] at h
  exact_mod_cast h

end CatLib.QuantumGroup.Lusztig
