/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:03:39 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightAverage

/-! # Inner implementation of the normalizer action

For x normalizing K, average translates of x⁻¹ over K. Multiplying a
nonvanishing average by x yields an implementer in the span of K.
The same averaging identity produces its inverse in that span.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

/-- A unit in the algebra of K implementing conjugation by x. -/
structure Implements (K : Subgroup E) (x : E) (u : Dˣ) : Prop where
  mem : (u : D) ∈ M.space K
  inv : (↑u⁻¹ : D) ∈ M.space K
  act : ∀ t ∈ K, (u : D) * M.ρ t = M.ρ (conj x t) * u

variable [Finite E] [FiniteDimensional k D]
variable (ak : A ≤ K) (kg : K ≤ G) (full : NoRegularCosets K A χ)
  (ord : (Nat.card G : k) ≠ 0) {x : E} (hx : x ∈ G) (nx : x ∈ normalizer (K : Set E))

include ak kg full ord hx nx

omit hx in
/-- Every nonzero intertwiner in the span is a unit there. -/
theorem unit_of_intertwiner {u : D} (hu : u ∈ M.space K) (ne : u ≠ 0)
    (act : ∀ t ∈ K, u * M.ρ t = M.ρ (conj x t) * u) :
    ∃ v : Dˣ, M.Implements K x v ∧ (v : D) = u := by
  let := Fintype.ofFinite K
  obtain ⟨b, h⟩ := M.exists_avg_ne ak kg full ord ne
  let c := (Nat.card K : k) * M.τ (u * M.ρ b.val)
  let v := ∑ t : K, M.ρ t.val * M.ρ (conj x (b.val * t.val⁻¹))
  have mem : v ∈ M.space K := (M.space K).sum_mem fun t _ =>
    M.mul_mem kg (M.mem t.property)
      (M.mem ((mem_normalizer_iff.mp nx _).mp (K.mul_mem b.property (K.inv_mem t.property))))
  have eq : v * u = M.avg K (u * M.ρ b.val) := by
    unfold v avg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, ← act _ (K.mul_mem b.property (K.inv_mem t.property)),
      M.mul (kg b.property) (kg (K.inv_mem t.property)), mul_assoc, mul_assoc]
  have scalar := M.avg_eq kg full (M.mul_mem kg hu (M.mem b.property))
  rw [← mul_smul] at scalar
  have hc : c ≠ 0 := by
    intro h0
    apply h
    rw [scalar, show (Nat.card K : k) * _ = 0 from h0, zero_smul]
  have left : (c⁻¹ • v) * u = 1 := by
    rw [smul_mul_assoc, eq, scalar, inv_smul_smul₀ hc]
  let L := LinearMap.mul k D u
  have inj : Function.Injective L := by
    intro a b h
    have e := congrArg (fun z => (c⁻¹ • v) * z) (show u*a = u*b from h)
    simpa only [← mul_assoc, left, one_mul] using e
  have right : u * (c⁻¹ • v) = 1 := by
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective inj 1
    change u * z = 1 at hz
    have e : c⁻¹ • v = z := by
      calc
        _ = (c⁻¹ • v) * (u*z) := by rw [hz, mul_one]
        _ = z := by rw [← mul_assoc, left, one_mul]
    rwa [e]
  exact ⟨⟨u, c⁻¹ • v, right, left⟩, ⟨hu, (M.space K).smul_mem _ mem, act⟩, rfl⟩

/-- Existence over the given ground field. -/
theorem exists_implementer [Nontrivial D] : ∃ u : Dˣ, M.Implements K x u := by
  let := Fintype.ofFinite K
  have neg : M.ρ x⁻¹ ≠ 0 := by
    intro h
    exact zero_ne_one (by simpa only [h, zero_mul] using M.inv_mul hx)
  obtain ⟨b, ne⟩ := M.exists_avg_ne ak kg full ord neg
  let v := M.avg K (M.ρ x⁻¹ * M.ρ b.val)
  have h : M.ρ x * v ≠ 0 := by
    intro e
    apply ne
    change v = 0
    rw [← one_mul v, ← M.inv_mul hx, mul_assoc, e, mul_zero]
  have mem : M.ρ x * v ∈ M.space K := by
    unfold v avg
    rw [Finset.mul_sum]
    refine (M.space K).sum_mem fun t _ => ?_
    have hit := M.conj_mem hx nx kg (M.mem t.property)
    simpa only [mul_assoc] using M.mul_mem kg (M.mul_mem kg hit (M.mem b.property))
      (M.mem (K.inv_mem t.property))
  have act (t : E) (ht : t ∈ K) : M.ρ x * v * M.ρ t = M.ρ (conj x t) * (M.ρ x * v) := by
    have e : M.ρ t * v = v * M.ρ t := (M.avg_commutes kg ht _).eq
    rw [M.conj_eq hx (kg ht), mul_assoc _ (M.ρ x⁻¹), ← mul_assoc (M.ρ x⁻¹),
      M.inv_mul hx, one_mul, mul_assoc, mul_assoc, e]
  obtain ⟨u, hu, _⟩ := M.unit_of_intertwiner ak kg full ord nx mem h act
  exact ⟨u, hu⟩

end WeightModel
end CatLib.ProjectiveRep
