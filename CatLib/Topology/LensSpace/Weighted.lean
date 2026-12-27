/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:51:28 +08:00
-/
module

public import CatLib.Topology.LensSpace.Cover
public import CatLib.Topology.LensSpace.Unknot
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Weighted lens spaces and coordinate symmetries -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Topology
open scoped ComplexConjugate
variable (p : ℕ) (q : ℤ)

/-- Multiply the two coordinates by the prescribed phases. -/
def weightedTurn (s : deck p) (x : ThreeSphere) : ThreeSphere := ⟨((s.val : ℂ) * x.val.1, (s.val ^ q : Circle) * x.val.2), by
    simpa [norm_mul] using x.property⟩

/-- The cyclic action with weights `1` and `q` on the unit three-sphere. -/
@[instance_reducible] def weightedAction : MulAction (deck p) ThreeSphere where
  smul := weightedTurn p q
  one_smul x := by
    change weightedTurn p q 1 x = x
    exact Subtype.ext (by simp [weightedTurn])
  mul_smul s t x := by
    change weightedTurn p q (s * t) x = weightedTurn p q s (weightedTurn p q t x)
    exact Subtype.ext (by simp [weightedTurn, mul_zpow, mul_assoc])

/-- The quotient relation for the weighted action. -/
def weightedOrbit : Setoid ThreeSphere :=
  letI := weightedAction p q
  MulAction.orbitRel (deck p) ThreeSphere

theorem weightedOrbit_def (x y : ThreeSphere) : (weightedOrbit p q).r x y ↔
    ∃ s : deck p, y.val.1 = (s.val : ℂ) * x.val.1 ∧ y.val.2 = (s.val ^ q : Circle) * x.val.2 := by
  let := weightedAction p q
  have swap : (weightedOrbit p q).r x y ↔ (weightedOrbit p q).r y x :=
    ⟨(weightedOrbit p q).symm, (weightedOrbit p q).symm⟩
  refine swap.trans (exists_congr fun s => ?_)
  change s • x = y ↔ _
  rw [eq_comm, Subtype.ext_iff, Prod.ext_iff]
  rfl

/-- The lens space `L(p,q)` presented as a sphere quotient. -/
abbrev Weighted := Quotient (weightedOrbit p q)

/-- The deck group description agrees with the generator presentation. -/
theorem weightedOrbit_iff [NeZero p] (x y : ThreeSphere) :
    (weightedOrbit p q).r x y ↔ ∃ k : ℤ,
      y.val.1 = (root p ^ k : Circle) * x.val.1 ∧
      y.val.2 = (root p ^ (q * k) : Circle) * x.val.2 := by
  rw [weightedOrbit_def]
  constructor
  · rintro ⟨s, hs⟩
    have h : s.val ^ p = 1 := s.property
    obtain ⟨i, hi⟩ := (arc_range p 0 s.val).mpr (by simpa using h)
    refine ⟨i, ?_⟩
    rw [mul_comm q, zpow_mul, zpow_natCast, show root p ^ i.val = s.val by simpa [arc] using hi]
    exact hs
  · rintro ⟨k, h⟩
    refine ⟨⟨root p ^ k, show (root p ^ k) ^ p = 1 by rw [← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, root_pow, one_zpow]⟩, ?_⟩
    rwa [mul_comm q k, zpow_mul] at h

variable {p q} {r : ℤ}

private theorem deck_zpow (s : deck p) (h : q ≡ r [ZMOD p]) :
    s.val ^ q = s.val ^ r :=
  zpow_eq_zpow_iff_modEq.mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one (show s.val ^ p = 1 from s.property))))

/-- The second weight only depends on its class modulo the order. -/
def Weighted.congr (h : q ≡ r [ZMOD p]) : Weighted p q ≃ₜ Weighted p r :=
  Homeomorph.Quotient.congrRight fun x y => by
    rw [weightedOrbit_def, weightedOrbit_def]
    exact exists_congr fun s => by rw [deck_zpow s h]

/-- Complex conjugation in the second coordinate reverses the second weight. -/
def Weighted.neg (p : ℕ) (q : ℤ) : Weighted p q ≃ₜ Weighted p (-q) := by
  let c (x : ThreeSphere) : ThreeSphere :=
    ⟨(x.val.1, conj x.val.2), by simpa using x.property⟩
  have hc : Function.Involutive c := fun x => Subtype.ext (by simp [c])
  have ct : Continuous c := Continuous.subtype_mk (by fun_prop) _
  let e : ThreeSphere ≃ₜ ThreeSphere := ⟨hc.toPerm, ct, ct⟩
  refine Homeomorph.Quotient.congr e fun x y => ?_
  rw [weightedOrbit_def, weightedOrbit_def]
  refine exists_congr fun s => ?_
  change _ ∧ y.val.2 = _ ↔ _ ∧ conj y.val.2 = (s.val ^ (-q) : Circle) * conj x.val.2
  rw [zpow_neg, Circle.coe_inv_eq_conj, ← map_mul, (starRingEnd ℂ).injective.eq_iff]
  rfl

theorem exchange_orbit (h : q * r ≡ 1 [ZMOD p]) {x y : ThreeSphere}
    (e : (weightedOrbit p q).r x y) : (weightedOrbit p r).r (exchange x) (exchange y) := by
  rw [weightedOrbit_def] at e ⊢
  obtain ⟨s, h₁, h₂⟩ := e
  refine ⟨s ^ q, h₂, ?_⟩
  change y.val.1 = (↑((s ^ q).val ^ r) : ℂ) * x.val.1
  rw [Subgroup.coe_zpow, ← zpow_mul, deck_zpow s h, zpow_one, h₁]

/-- Exchanging the complex coordinates inverts the weight. -/
def Weighted.inv (h : q * r ≡ 1 [ZMOD p]) : Weighted p q ≃ₜ Weighted p r := by
  have ct : Continuous exchange := Continuous.subtype_mk (by fun_prop) _
  let e : ThreeSphere ≃ₜ ThreeSphere := ⟨involutive_exchange.toPerm, ct, ct⟩
  exact Homeomorph.Quotient.congr e fun x y =>
    ⟨exchange_orbit h, exchange_orbit (x := exchange x) (y := exchange y) (by rwa [mul_comm])⟩

/-- The sufficient direction of the lens space homeomorphism criterion (R834).
These explicit symmetries do not need separate coprimality hypotheses. -/
theorem Weighted.nonempty_homeomorph
    (h : (q * r ≡ 1 [ZMOD p] ∨ q * r ≡ -1 [ZMOD p]) ∨
      (r ≡ q [ZMOD p] ∨ r ≡ -q [ZMOD p])) : Nonempty (Weighted p q ≃ₜ Weighted p r) := by
  rcases h with (h | h) | (h | h)
  · exact ⟨Weighted.inv h⟩
  · exact ⟨(Weighted.neg p q).trans (Weighted.inv (by rw [neg_mul]; simpa using h.neg))⟩
  · exact ⟨Weighted.congr h.symm⟩
  · exact ⟨(Weighted.neg p q).trans (Weighted.congr h.symm)⟩

theorem one_project (a : Solid) : one (project 1 a) = sphereMap a :=
  (sphere_fibers _ _).mpr ((quotient 1).surjective _).choose_spec

/-- The deck action in the solid torus presentation has weights `(-1,1)`
on the unit sphere, hence weights `(1,-1)` after inverting the generator. -/
theorem weightedOrbit_neg_one (p : ℕ) (x y : Space 1) :
    (weightedOrbit p (-1)).r (one x) (one y) ↔ powerCover 1 p x = powerCover 1 p y := by
  rw [weightedOrbit_def, eq_comm, cover_orbit]
  obtain ⟨⟨z, t⟩, rfl⟩ := (quotient 1).surjective x
  rw [one_project]
  constructor
  · rintro ⟨s, a, b⟩
    refine ⟨s⁻¹, one.injective ?_⟩
    change one (turnPhase 1 _ _) = _
    rw [turnPhase_project, one_project]
    apply Subtype.ext
    apply Prod.ext
    · rw [a]
      simp [sphereMap, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · rw [b]
      simp [sphereMap, mul_comm, mul_left_comm, mul_assoc]
  · rintro ⟨s, rfl⟩
    rw [← weightedOrbit_def]
    change (weightedOrbit p (-1)).r _ (one (turnPhase 1 _ _))
    rw [turnPhase_project, one_project, weightedOrbit_def]
    exact ⟨s⁻¹, by simp [sphereMap, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]⟩

/-- The unweighted surgery model used by CatLib is the `q = -1` member. -/
def Weighted.surgery (p : ℕ) [NeZero p] : Weighted p (-1) ≃ₜ Space p := by
  let f : C(Space 1, Space (1*p)) := ⟨powerCover 1 p, continuous_cover 1 p⟩
  have hf : IsQuotientMap f :=
    (continuous_cover 1 p).isClosedMap.isQuotientMap (continuous_cover 1 p) (cover_surjective 1 p)
  let e : Quotient (Setoid.ker f) ≃ₜ Weighted p (-1) :=
    Homeomorph.Quotient.congr one fun x y => (weightedOrbit_neg_one p x y).symm
  exact (congrArg (fun n => Weighted p (-1) ≃ₜ Space n) (one_mul p)).mp
    (e.symm.trans hf.homeomorph)


/-- The quotient projection is a covering if the weights are coprime to the order. -/
theorem Weighted.quotientCovering [NeZero p] (hq : IsCoprime (p : ℤ) q) :
    letI := weightedAction p q
    IsQuotientCoveringMap (Quotient.mk (weightedOrbit p q)) (deck p) := by
  let := weightedAction p q
  let : CompactSpace ThreeSphere := one.compactSpace
  let : Finite (deck p) := Nat.finite_of_card_ne_zero ((deck_card p).symm ▸ NeZero.ne p)
  let : ProperlyDiscontinuousSMul (deck p) ThreeSphere := ⟨fun _ _ => Set.toFinite _⟩
  let : ContinuousConstSMul (deck p) ThreeSphere := ⟨fun s =>
    Continuous.subtype_mk (f := fun x : ThreeSphere =>
      ((s.val : ℂ) * x.val.1, (s.val ^ q : Circle) * x.val.2)) (by fun_prop) _⟩
  let : IsCancelSMul (deck p) ThreeSphere := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro s x hs
    apply Subtype.ext
    change s.val = 1
    obtain ⟨h, g⟩ := Prod.mk.inj (congrArg Subtype.val hs)
    by_cases hz : x.val.1 = 0
    · have hn : x.val.2 ≠ 0 := fun e => by simpa [hz,e] using x.property
      have hq' : s.val ^ q = 1 :=
        Circle.ext (mul_right_cancel₀ hn (g.trans (by simp)))
      obtain ⟨a,b,e⟩ := hq
      have hp : s.val ^ p = 1 := s.property
      calc
        s.val = s.val ^ (a * (p : ℤ) + b * q) := by rw [e, zpow_one]
        _ = 1 := by rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul,
          zpow_natCast, hp, hq', one_zpow, one_zpow, one_mul]
    · exact Circle.ext (mul_right_cancel₀ hz (h.trans (by simp)))
  exact isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul Quotient.eq

/-- For coprime weights the map from the unit sphere is a p-sheeted covering. -/
theorem Weighted.covering [NeZero p] (hq : IsCoprime (p : ℤ) q) :
    IsCoveringMap (Quotient.mk (weightedOrbit p q)) ∧
      ∀ x : Weighted p q, Nat.card (Quotient.mk (weightedOrbit p q) ⁻¹' {x}) = p := by
  let := weightedAction p q
  refine ⟨(Weighted.quotientCovering hq).isCoveringMap, ?_⟩
  rintro ⟨x⟩
  exact (Nat.card_congr ((Weighted.quotientCovering hq).fiberEquivGroup
    ⟨x, rfl⟩)).trans (deck_card p)

end CatLib.LensSpace.Geometry
