/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:24:44 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightInertia
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD

/-! # Stabilizers and coprime invariant extensions of linear characters

Let A ≤ B be normal subgroups of G. An extension of a G-invariant character
of A to B defines an inertia subgroup. When P/A and B/A have coprime orders,
one may choose the extension so that its inertia subgroup contains P.
The proof combines two invariant characters by Bézout's identity.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut

variable {E k : Type*} [Group E] [Field k] {G A B P J : Subgroup E} {χ φ : E → kˣ}

/-- A character on a subgroup respects natural powers on that subgroup. -/
theorem pow (w : InvariantWeight G A χ) {a : E} (ha : a ∈ A) (n : ℕ) :
    χ (a ^ n) = χ a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, w.mul (A.pow_mem ha n) ha, ih, pow_succ]

variable (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G)
    (normal : G ≤ normalizer (B : Set E))
    (mul : ∀ {a b : E}, a ∈ B → b ∈ B → φ (a*b) = φ a * φ b)
    (agree : ∀ a ∈ A, φ a = χ a)

include w sub le normal mul agree

/-- The stabilizer in G of an extension to B is its inertia subgroup. -/
theorem exists_weightInertia : ∃ J, WeightInertia G A χ J B φ := by
  let I : Subgroup E :=
    { carrier := {g | g ∈ G ∧ ∀ a ∈ B, φ (conj g a) = φ a}
      one_mem' := ⟨G.one_mem, fun a _ => by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, invx⟩ ⟨hy, invy⟩
        refine ⟨G.mul_mem hx hy, fun a ha => ?_⟩
        have mem : conj y a ∈ B := (mem_normalizer_iff.mp (normal hy) a).mp ha
        rw [map_mul, MulAut.mul_apply, invx _ mem, invy _ ha]
      inv_mem' := by
        rintro x ⟨hx, invx⟩
        refine ⟨G.inv_mem hx, fun a ha => ?_⟩
        have mem : conj x⁻¹ a ∈ B := (mem_normalizer_iff.mp (normal (G.inv_mem hx)) a).mp ha
        have h := invx _ mem
        rwa [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          MulAut.one_apply, eq_comm] at h }
  have bi : B ≤ I := by
    intro g hg
    refine ⟨le hg, fun a ha => ?_⟩
    rw [conj_apply, mul (B.mul_mem hg ha) (B.inv_mem hg), mul hg ha, mul_comm (φ g),
      ← mul ha hg, ← mul (B.mul_mem ha hg) (B.inv_mem hg), mul_assoc, mul_inv_cancel, mul_one]
  have ig : I ≤ G := fun _ h => h.1
  exact ⟨I, w, ⟨bi, ig.trans normal, mul, fun hg ha => hg.2 _ ha⟩,
    sub, ig, normal, agree, fun _ hg e => ⟨hg, e⟩⟩

variable [Finite E] (ap : A ≤ P) (pg : P ≤ G)

include ap pg

/-- Taking a product over P/A gives a P-invariant character of B
extending the [P : A]-th power of the original weight. -/
theorem exists_norm_extension :
    ∃ ν : E → kˣ,
      (∀ {a b : E}, a ∈ B → b ∈ B → ν (a*b) = ν a * ν b) ∧
      (∀ a ∈ A, ν a = χ a ^ A.relIndex P) ∧
      ∀ g ∈ P, ∀ b ∈ B, ν (conj g b) = ν b := by
  classical
  obtain ⟨J, i⟩ := w.exists_weightInertia sub le normal mul agree
  have : (A.subgroupOf P).Normal := (normal_subgroupOf_iff_le_normalizer ap).mpr
    (pg.trans w.normal)
  let Q := P ⧸ A.subgroupOf P
  let π : P →* Q := QuotientGroup.mk' (A.subgroupOf P)
  let r : Q → P := Quotient.out
  have sec (z : Q) : π (r z) = z := QuotientGroup.out_eq' z
  let := Fintype.ofFinite Q
  let t (y : P) (b : E) := φ (conj y.val b)
  have mem (y : P) {b : E} (hb : b ∈ B) : conj y.val b ∈ B :=
    (mem_normalizer_iff.mp (normal (pg y.property)) b).mp hb
  have same (x y : P) (eq : π x = π y) (b : E) (hb : b ∈ B) : t x b = t y b := by
    have belong : x * y⁻¹ ∈ A.subgroupOf P := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (x * y⁻¹) = 1
      rw [map_mul, map_inv, eq, mul_inv_cancel]
    have ins := i.upper.le (sub (show x.val * y.val⁻¹ ∈ A from belong))
    have h := i.upper.invariant ins (mem y hb)
    rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right] at h
  refine ⟨fun b => ∏ z : Q, t (r z) b, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => by
      dsimp only [t]
      rw [map_mul, mul (mem _ ha) (mem _ hb)]
  · intro a ha
    have eq (z : Q) : t (r z) a = χ a := by
      have g := pg (r z).property
      exact (agree _ (w.conj_mem g ha)).trans (w.invariant g ha)
    simp only [eq, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  · intro g hg b hb
    let u : P := ⟨g, hg⟩
    refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulRight (π u)) (fun z => t (r z) b))
    apply Finset.prod_congr rfl
    intro z _
    change φ (conj (r z).val (conj u.val b)) = t (r (z * π u)) b
    rw [← MulAut.mul_apply, ← map_mul]
    exact same (r z * u) (r (z * π u)) (by rw [map_mul, sec, sec]) b hb

variable (cop : Nat.Coprime (A.relIndex P) (A.relIndex B))

include cop

/-- A P-invariant extension exists whenever an extension exists and
the indices [P : A] and [B : A] are coprime. No assumption on the
characteristic of k is needed. -/
theorem exists_invariant_extension :
    ∃ ψ : E → kˣ,
      (∀ {a b : E}, a ∈ B → b ∈ B → ψ (a*b) = ψ a * ψ b) ∧
      (∀ a ∈ A, ψ a = χ a) ∧
      ∀ g ∈ P, ∀ b ∈ B, ψ (conj g b) = ψ b := by
  obtain ⟨ν, hν, res, inv⟩ := w.exists_norm_extension sub le normal mul agree ap pg
  obtain ⟨J, i⟩ := w.exists_weightInertia sub le normal mul agree
  let m := A.relIndex P
  let n := A.relIndex B
  -- The n-th power factors through the original invariant weight on A.
  have fixed (g : E) (hg : g ∈ G) (b : E) (hb : b ∈ B) :
      φ (conj g b) ^ n = φ b ^ n := by
    have : (A.subgroupOf B).Normal :=
      (normal_subgroupOf_iff_le_normalizer sub).mpr (le.trans w.normal)
    have ha : b ^ n ∈ A := (A.subgroupOf B).pow_index_mem ⟨b, hb⟩
    have mem : conj g b ∈ B := (mem_normalizer_iff.mp (normal hg) b).mp hb
    rw [← i.upper.pow mem, ← map_pow, agree _ (w.conj_mem hg ha), w.invariant hg ha,
      ← i.upper.pow hb, agree _ ha]
  refine ⟨fun b => ν b ^ m.gcdA n * (φ b ^ n) ^ m.gcdB n, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro a b ha hb
    rw [hν ha hb, mul ha hb, mul_pow, mul_zpow, mul_zpow, mul_mul_mul_comm]
  · intro a ha
    rw [res _ ha, agree _ ha]
    change (χ a ^ m) ^ m.gcdA n * (χ a ^ n) ^ m.gcdB n = χ a
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← Nat.gcd_eq_gcd_ab, show m.gcd n = 1 from cop, Nat.cast_one, zpow_one]
  · intro g hg b hb
    rw [inv g hg b hb, fixed g (pg hg) b hb]

/-- The extension can be chosen with inertia subgroup containing P. -/
theorem exists_weightInertia_of_coprime :
    ∃ (J : Subgroup E) (ψ : E → kˣ), WeightInertia G A χ J B ψ ∧ P ≤ J := by
  obtain ⟨ψ, hψ, res, inv⟩ := w.exists_invariant_extension sub le normal mul agree ap pg cop
  obtain ⟨J, i⟩ := w.exists_weightInertia sub le normal hψ res
  exact ⟨J, ψ, i, fun g hg => i.stab g (pg hg) (inv g hg)⟩

end CatLib.ProjectiveRep.InvariantWeight
