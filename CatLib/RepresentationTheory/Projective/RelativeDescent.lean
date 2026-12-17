/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:23:18 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight
public import CatLib.RepresentationTheory.Projective.RegularCriterion

/-! # Descent of a fully ramified invariant character

A section of a quotient map need not preserve multiplication. Applying
an invariant linear character to its multiplicative discrepancy gives
a normalized multiplier downstairs. On commuting pairs the ratio of
its two values is the character of the commutator of arbitrary lifts.
In particular the regular cosets give exactly the regular elements of
the quotient. Neither faithfulness of the character nor centrality of
the kernel is required.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup MulAut
open scoped commutatorElement

variable {E Q k : Type*} [Group E] [Group Q] [Field k] (π : E →* Q) (G : Subgroup E)
  (sur : Function.Surjective (π.comp G.subtype)) {A : Subgroup E} (kernel : G ⊓ π.ker = A)
  {χ : E → kˣ} (w : InvariantWeight G A χ)

include sur kernel w in
/-- Choose a normalized section, push its factor set through χ and
compute the resulting multiplier on commuting pairs. -/
theorem exists_relative_multiplier :
    ∃ ψ : Q → Q → kˣ,
      IsActionGroupoidCocycle (1 : Q →* Equiv.Perm Unit) (fun _ => ψ) ∧
      ∀ x ∈ G, ∀ y ∈ G, Commute (π x) (π y) →
        χ ⁅x,y⁆ * ψ (π y) (π x) = ψ (π x) (π y) := by
  classical
  choose t ht using sur
  let s (q : Q) : E := if q = 1 then 1 else t q
  have one : s 1 = 1 := by simp [s]
  have mem (q : Q) : s q ∈ G := by
    unfold s
    split
    · exact G.one_mem
    · exact (t q).property
  have proj (q : Q) : π (s q) = q := by
    unfold s
    split
    · next e => exact (map_one π).trans e.symm
    · exact ht q
  let d (x y : Q) := s x * s y * (s (x*y))⁻¹
  have hd (x y : Q) : d x y ∈ A := by
    rw [← kernel]
    refine ⟨G.mul_mem (G.mul_mem (mem _) (mem _)) (G.inv_mem (mem _)), ?_⟩
    change π _ = 1
    simp [d, proj]
  let ψ := fun x y => χ (d x y)
  refine ⟨ψ, ?_, ?_⟩
  · refine ⟨fun _ x => ?_, fun _ x => ?_, fun _ x y z => ?_⟩
    · simp [ψ, d, one, w.one]
    · simp [ψ, d, one, w.one]
    · have cocycle : d x y * d (x*y) z = conj (s x) (d y z) * d x (y*z) := by
        unfold d
        rw [conj_apply, mul_assoc x y z]
        group
      dsimp only [ψ]
      rw [← w.mul (hd x y) (hd (x*y) z), cocycle,
        w.mul (w.conj_mem (mem _) (hd _ _)) (hd _ _), w.invariant (mem _) (hd _ _)]
  intro x hx y hy comm
  let r (z : E) := z * (s (π z))⁻¹
  have hr (z : E) (hz : z ∈ G) : r z ∈ A := by
    rw [← kernel]
    refine ⟨G.mul_mem hz (G.inv_mem (mem _)), ?_⟩
    change π _ = 1
    simp [r, proj]
  have factor (u : E) (hu : u ∈ G) (v : E) (hv : v ∈ G) :
      χ (r (u*v)) = χ (r u) * χ (r v) * ψ (π u) (π v) := by
    have split : r (u*v) = (r u * conj (s (π u)) (r v)) * d (π u) (π v) := by
      unfold r d
      rw [conj_apply, map_mul]
      group
    rw [split, w.mul (A.mul_mem (hr _ hu) (w.conj_mem (mem _) (hr _ hv))) (hd _ _),
      w.mul (hr _ hu) (w.conj_mem (mem _) (hr _ hv)), w.invariant (mem _) (hr _ hv)]
  have inside : ⁅x,y⁆ ∈ A := by
    rw [← kernel]
    refine ⟨G.commutator_le_self (commutator_mem_commutator hx hy), ?_⟩
    change π ⁅x,y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact comm
  have lift : χ ⁅x,y⁆ * χ (r (y*x)) = χ (r (x*y)) := by
    rw [← w.mul inside (hr _ (G.mul_mem hy hx))]
    unfold r
    rw [map_mul, map_mul, comm.eq, commutatorElement_def]
    group
  rw [factor y hy x hx, factor x hx y hy, mul_comm (χ (r y)) (χ (r x)),
    mul_left_comm] at lift
  exact mul_left_cancel lift

include sur kernel w in
/-- The quotient of a fully ramified invariant weight is of central
type if the group order of the quotient is invertible. -/
theorem isCentralType_of_no_regular_cosets [Finite Q]
    (h : NoRegularCosets G A χ) (hcard : (Nat.card Q : k) ≠ 0) : IsCentralType k Q := by
  obtain ⟨ψ, hc, pair⟩ := exists_relative_multiplier π G sur kernel w
  refine ⟨ψ, hc, isSimpleRing_of_no_regular hc hcard ?_⟩
  intro g ne
  obtain ⟨x, rfl⟩ := sur g
  change π x.val ≠ 1 at ne
  by_contra! all
  apply ne
  have reg : RegularOver G A χ x.val := by
    intro t ht mem
    rw [← kernel] at mem
    have e : π ⁅t,x.val⁆ = 1 := mem.2
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at e
    apply mul_right_cancel (b := ψ (π x.val) (π t))
    rw [pair t ht x.val x.property e, one_mul]
    exact all (π t) e
  have mem := h x.val x.property reg
  rw [← kernel] at mem
  exact mem.2

end CatLib.ProjectiveRep
