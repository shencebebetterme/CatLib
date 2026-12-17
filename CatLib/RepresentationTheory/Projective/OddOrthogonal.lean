/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:42:50 +08:00
-/
module

public import CatLib.GroupTheory.OrthogonalNormalizer
public import CatLib.RepresentationTheory.Projective.OddSection
public import CatLib.RepresentationTheory.Projective.CoprimeWeight

/-! # Removing the moved factor of odd order

Write K as a central product modulo A of a central section B and
its orthogonal complement C. Put U = N_G(CP) and H = N_G(P). Then
G = BU and U = CH. A regular coset of U lifts unchanged to a regular
coset of G when B/A has odd order and is moved by P. The argument
uses the paired norm in place of an extension of a Weil representation.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace CoprimeWeight
open OrthogonalNormalizer

variable [Finite E] {p : ℕ} {K P C : Subgroup E} (d : CoprimeWeight G A K P χ p)
    (sub : A ≤ B) (bk : B ≤ K) (nb : G ≤ normalizer (B : Set E)) (cent : ⁅K,B⁆ ≤ A)
    (ck : C ≤ K) (nc : G ≤ normalizer (C : Set E))
    (orth : ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1)
    (moved : B ⊓ (G ⊓ normalizer (P : Set E)) = A)
    (odd : ¬ 2 ∣ A.relIndex B)

local notation "H" => G ⊓ normalizer (P : Set E)
local notation "U" => G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)

include d sub bk nb cent ck nc orth moved

/-- On a fixed coset of B/A the scalar for an element of U agrees
with that of its H-factor and has order dividing two. -/
theorem orthogonal_commutator_sq {u b : E} (hu : u ∈ U) (hb : b ∈ B)
    (mem : ⁅u,b⁆ ∈ A) : χ ⁅u,b⁆ ^ 2 = 1 := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  obtain ⟨c,hc,h,hh,rfl⟩ := factor_normalizer ck d.kg d.pg d.weight.normal nc
    d.normal d.inter pp d.coprime hu
  have eq : ⁅c*h,b⁆ = conj c ⁅h,b⁆ * ⁅c,b⁆ := commutatorElement_mul_left_eq_conj_mul _ _ _
  have cb := cent (commutator_mem_commutator (ck hc) hb)
  rw [eq] at mem ⊢
  have cm := (A.mul_mem_cancel_right cb).mp mem
  have cg := d.kg (ck hc)
  have hm : ⁅h,b⁆ ∈ A := (mem_normalizer_iff.mp (d.weight.normal cg) _).mpr cm
  rw [d.weight.mul cm cb, orth c hc b hb, mul_one, d.weight.invariant cg hm]
  have cop : ¬ p ∣ A.relIndex B := by
    intro dvd
    apply d.coprime
    rw [← relIndex_mul_relIndex A B K sub bk]
    exact dvd_mul_of_dvd_left dvd _
  exact d.weight.commutator_sq sub (bk.trans d.kg) d.ap d.pg nb
    ((commutator_mono_left bk).trans cent) pp cop moved hh hb hm

include odd in
/-- For odd B/A there is no sign ambiguity. -/
theorem orthogonal_commutator {u b : E} (hu : u ∈ U) (hb : b ∈ B)
    (mem : ⁅u,b⁆ ∈ A) : χ ⁅u,b⁆ = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (Nat.prime_two.coprime_iff_not_dvd.mpr odd)
    (orderOf_dvd_iff_pow_eq_one.mpr
      (d.orthogonal_commutator_sq sub bk nb cent ck nc orth moved hu hb mem))
    (orderOf_dvd_iff_pow_eq_one.mpr
      (d.weight.commutator_pow_index sub (bk.trans d.kg) hu.1 hb mem))

include odd in
/-- An element regular in U is regular in G. -/
theorem odd_orthogonal_descent (bc : B ⊓ C = A) (join : B ⊔ C = K) :
    NoRegularCosets (U) A χ := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  have inter := inf_eq_of_moved bk ck d.pg nb nc d.inter bc moved
  intro x hx reg
  apply d.ramified x hx.1
  intro g hg mem
  obtain ⟨b, hb, u, hu, rfl⟩ := factor d.kg d.pg d.weight.normal nb nc
    d.normal d.product d.inter join pp d.coprime hg
  have ub : ⁅x,b⁆ ∈ B :=
    le_normalizer_iff_commutator_le_right.mp nb (commutator_mem_commutator hx.1 hb)
  have eq : ⁅b*u,x⁆ = conj b ⁅u,x⁆ * ⁅b,x⁆ := commutatorElement_mul_left_eq_conj_mul _ _ _
  rw [eq] at mem ⊢
  have bx : ⁅b,x⁆ ∈ B := by rw [← commutatorElement_inv]; exact B.inv_mem ub
  have ux : ⁅u,x⁆ ∈ A := by
    rw [← inter]
    have m := (B.mul_mem_cancel_right bx).mp (sub mem)
    exact ⟨(mem_normalizer_iff.mp (nb (d.kg (bk hb))) _).mpr m,
      (U).mul_mem ((U).mul_mem ((U).mul_mem hu hx) ((U).inv_mem hu)) ((U).inv_mem hx)⟩
  have hit := d.weight.conj_mem (d.kg (bk hb)) ux
  have val := (A.mul_mem_cancel_left hit).mp mem
  rw [d.weight.mul hit val, d.weight.invariant (d.kg (bk hb)) ux, reg u hu ux, one_mul]
  have xb : ⁅x,b⁆ ∈ A := by rw [← commutatorElement_inv]; exact A.inv_mem val
  rw [← commutatorElement_inv, d.weight.inv xb,
    d.orthogonal_commutator sub bk nb cent ck nc orth moved odd hx hb xb, inv_one]

end CoprimeWeight
end CatLib.ProjectiveRep
