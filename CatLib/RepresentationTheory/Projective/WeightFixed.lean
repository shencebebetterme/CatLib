/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:26:10 +08:00
-/
module

public import CatLib.GroupTheory.RelativeFrattini
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import CatLib.RepresentationTheory.Projective.WeightOrbit

/-! # The fixed case of the coprime scalar correspondence

Suppose P acts trivially on the central section B/A of K/A. Then the
inertia group of a P-invariant extension contains every conjugate of P.
Frattini's argument transfers the regularity test on B to the normalizer,
and scalar Clifford theory transfers the remaining test to its inertia
subgroup. All normalizers are taken inside the indicated group.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace WeightInertia

variable {K P : Subgroup E}
    (i : WeightInertia G A χ J B φ) (pj : P ≤ J)
    (fixed : ⁅P, B⁆ ≤ A)

include i pj fixed

/-- All conjugates of P stabilize the extension. The character of
the commutator in A is independent of the extension chosen. -/
theorem conjugate_le_inertia (x : E) (hx : x ∈ G) :
    P.map (conj x) ≤ J := by
  rintro _ ⟨u, hu, rfl⟩
  have ug := i.le (pj hu)
  have c : conj x u ∈ G := G.mul_mem (G.mul_mem hx ug) (G.inv_mem hx)
  apply i.stab _ c
  intro b hb
  let a := conj x⁻¹ b
  have ha : a ∈ B := (mem_normalizer_iff.mp (i.normal (G.inv_mem hx)) _).mp hb
  have ca : conj x a = b := by simp [a, mul_assoc]
  have mem : ⁅u,a⁆ ∈ A := fixed (commutator_mem_commutator hu ha)
  have cmem := i.base.conj_mem hx mem
  have eq : ⁅conj x u, b⁆ = conj x ⁅u,a⁆ := by rw [map_commutatorElement, ca]
  rw [conj_eq_commutatorElement_mul, eq, i.upper.mul (i.sub cmem) hb,
    i.agree _ cmem, i.base.invariant hx mem, ← i.agree _ mem, i.upper.commutator (pj hu) ha,
    one_mul]

variable [Finite E] {p n : ℕ} [Fact p.Prime]
    (ap : A ≤ P) (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ P.relIndex (K ⊔ P))
    (nk : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (kg : K ≤ G) (kn : P ≤ normalizer (K : Set E)) (central : ⁅K, B⁆ ≤ A)

include ap pp cop nk central kg kn

/-- The inertia element in the Frattini factorization contributes
the trivial scalar. Thus only normalizer elements need to be tested. -/
theorem fixed_test (h : NoRegularCosets G A χ) (b : E) (hb : b ∈ B)
    (reg : RegularOver (G ⊓ normalizer (P : Set E)) A χ b) : b ∈ A := by
  apply h b (i.le (i.upper.le hb))
  intro g hg mem
  obtain ⟨t, ht, j, hj, rfl⟩ := relative_frattini_factor_inf ap pp cop i.base.normal
    i.le nk (i.conjugate_le_inertia pj fixed) pj hg
  have cj : ⁅K ⊔ P, B⁆ ≤ A := by
    apply commutator_le.mpr
    intro z hz a ha
    change z ∈ (↑(K ⊔ P) : Set E) at hz
    rw [coe_mul_of_right_le_normalizer_left K P kn] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact A.mul_mem (i.base.conj_mem (kg hu) (fixed (commutator_mem_commutator hv ha)))
      (central (commutator_mem_commutator hu ha))
  have hit := cj (commutator_mem_commutator hj.1 hb)
  have ct := i.base.conj_mem ht.1 hit
  rw [commutatorElement_mul_left_eq_conj_mul] at mem ⊢
  have tm := (A.mul_mem_cancel_left ct).mp mem
  change χ (conj t ⁅j,b⁆ * ⁅t,b⁆) = 1
  rw [i.base.mul ct tm, i.base.invariant ht.1 hit, ← i.agree _ hit,
    i.upper.commutator hj.2 hb, reg t ht tm, one_mul]

/-- Descent from the smaller inertia problem when P fixes B/A. -/
theorem fixed_noRegularCosets (h : NoRegularCosets G A χ)
    (order : (Nat.card G : k) ≠ 0)
    (reduced : NoRegularCosets (B ⊔ (J ⊓ (G ⊓ normalizer (P : Set E)))) B φ) :
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ := by
  let H := G ⊓ normalizer (P : Set E)
  have bg := i.upper.le.trans i.le
  have bh : B ≤ H := le_inf bg (le_normalizer_iff_commutator_le_left.mpr (fixed.trans ap))
  have small : WeightInertia H A χ (J ⊓ H) B φ :=
    ⟨i.base.restrict (i.sub.trans bh) inf_le_left,
      i.upper.restrict (le_inf i.upper.le bh) inf_le_left,
      i.sub, inf_le_right, inf_le_left.trans i.normal, i.agree,
      fun g hg e => ⟨i.stab g hg.1 e, hg⟩⟩
  rw [sup_of_le_right small.upper.le] at reduced
  have card : (Nat.card H : k) ≠ 0 := by
    obtain ⟨d, eq⟩ := card_dvd_of_le (show H ≤ G from inf_le_left)
    intro z
    rw [eq, Nat.cast_mul, z, zero_mul] at order
    exact order rfl
  exact small.of_noRegularCosets (i.fixed_test pj fixed ap pp cop nk kg kn central h) reduced card

end WeightInertia
end CatLib.ProjectiveRep
