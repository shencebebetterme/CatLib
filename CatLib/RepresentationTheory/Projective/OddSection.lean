/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:41:30 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.OrbitProduct
public import CatLib.RepresentationTheory.Projective.WeightStabilizer

/-! # Scalars on fixed cosets in a section of odd order

Let P/A act with no nontrivial fixed point on B/A. For x normalizing
P and fixing bA, the commutator of x and b has character value of
order dividing two. The paired norm gives the bound up to a p-power,
and the order of B/A removes that p-power.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace InvariantWeight
variable [Finite E] (w : InvariantWeight G A χ)

include w
omit [Finite E] in
/-- Commutator scalars on fixed cosets have order dividing the size
of the section. -/
theorem commutator_pow_index (sub : A ≤ B) (bg : B ≤ G)
    {x b : E} (hx : x ∈ G) (hb : b ∈ B) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ ^ A.relIndex B = 1 := by
  have pow (n : ℕ) : ⁅x,b^n⁆ ∈ A ∧ χ ⁅x,b^n⁆ = χ ⁅x,b⁆ ^ n := by
    induction n with
    | zero => rw [pow_zero, commutatorElement_one_right, w.one, pow_zero]; exact ⟨A.one_mem,rfl⟩
    | succ n ih =>
      have eq : ⁅x,b^(n+1)⁆ = ⁅x,b^n⁆ * conj (b^n) ⁅x,b⁆ := by
        rw [pow_succ, commutatorElement_mul_right_eq_mul_conj, conj_apply]
        simp only [mul_assoc]
      have bn := G.pow_mem (bg hb) n
      have hit := w.conj_mem bn mem
      rw [eq]
      exact ⟨A.mul_mem ih.1 hit, by rw [w.mul ih.1 hit, w.invariant bn mem, ih.2, pow_succ]⟩
  have : (A.subgroupOf B).Normal := (normal_subgroupOf_iff_le_normalizer sub).mpr
    (bg.trans w.normal)
  have h : b ^ A.relIndex B ∈ A := (A.subgroupOf B).pow_index_mem ⟨b,hb⟩
  exact (pow _).2.symm.trans (w.commutator hx h)

variable {P : Subgroup E} {p n : ℕ} [hp : Fact p.Prime]
    (sub : A ≤ B) (bg : B ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nb : G ≤ normalizer (B : Set E)) (ab : ⁅B,B⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex B)
    (fixed : B ⊓ (G ⊓ normalizer (P : Set E)) = A)

include sub bg ap pg nb ab pp cop fixed

/-- Passing from P to a Sylow subgroup eliminates the p′-part of A
from the norm exponent. -/
theorem commutator_sq {x b : E} (hx : x ∈ G ⊓ normalizer (P : Set E))
    (hb : b ∈ B) (mem : ⁅x,b⁆ ∈ A) : χ ⁅x,b⁆ ^ 2 = 1 := by
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := P)
  let T := Q.1.map P.subtype
  have tp : T ≤ P := map_subtype_le _
  have gp : IsPGroup p T := Q.2.map P.subtype
  have prod : A ⊔ T = P := sup_sylow_of_relIndex_pow ap pp Q
  have idx : ¬ p ∣ T.relIndex P := by
    dsimp only [T]
    rw [relIndex, subgroupOf, comap_map_eq_self_of_injective P.subtype_injective]
    exact Q.not_dvd_index
  have incl : T.map (conj x) ≤ P :=
    (map_mono tp).trans (mem_normalizer_iff_map_conj_eq.mp hx.2).le
  obtain ⟨y, hy, yx⟩ := exists_mul_mem_normalizer_of_sylow (x := x) tp gp idx incl
  have expr : y ∈ (↑(T ⊔ A) : Set E) := by rw [sup_comm, prod]; exact hy
  rw [coe_mul_of_left_le_normalizer_right T A (tp.trans (pg.trans w.normal))] at expr
  obtain ⟨t, ht, a, ha, rfl⟩ := expr
  rw [mul_assoc] at yx
  have norm := ((normalizer (T : Set E)).mul_mem_cancel_left (le_normalizer ht)).mp yx
  have ax : ⁅a,b⁆ ∈ A := by
    rw [← commutatorElement_inv]
    exact A.inv_mem (ab (commutator_mem_commutator hb (sub ha)))
  have one : χ ⁅a,b⁆ = 1 := by
    rw [← commutatorElement_inv, w.inv (ab (commutator_mem_commutator hb (sub ha))),
      w.commutator (bg hb) ha, inv_one]
  have m := w.conj_mem (w.le ha) mem
  have eq : ⁅a*x,b⁆ = conj a ⁅x,b⁆ * ⁅a,b⁆ := commutatorElement_mul_left_eq_conj_mul _ _ _
  have h := w.commutator_paired_power bg pg nb ab prod fixed
    (G.mul_mem (w.le ha) hx.1) norm hb (eq.symm ▸ A.mul_mem m ax)
  rw [eq, w.mul m ax, w.invariant (w.le ha) mem, one, mul_one, mul_comm, pow_mul] at h
  have power := w.commutator_pow_index sub bg hx.1 hb mem
  obtain ⟨r, card⟩ := IsPGroup.iff_card.mp gp
  have rel : Nat.Coprime (Nat.card T) (A.relIndex B) := by
    rw [card]
    exact (hp.out.coprime_iff_not_dvd.mpr cop).pow_left r
  have pow2 : (χ ⁅x,b⁆ ^ 2) ^ A.relIndex B = 1 := by rw [pow_right_comm, power, one_pow]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes rel
    (orderOf_dvd_iff_pow_eq_one.mpr h) (orderOf_dvd_iff_pow_eq_one.mpr pow2))

/-- The scalar obstruction vanishes for a section of odd order. -/
theorem commutator_odd (odd : ¬ 2 ∣ A.relIndex B)
    {x b : E} (hx : x ∈ G ⊓ normalizer (P : Set E))
    (hb : b ∈ B) (mem : ⁅x,b⁆ ∈ A) : χ ⁅x,b⁆ = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (Nat.prime_two.coprime_iff_not_dvd.mpr odd)
    (orderOf_dvd_iff_pow_eq_one.mpr (w.commutator_sq sub bg ap pg nb ab pp cop fixed hx hb mem))
    (orderOf_dvd_iff_pow_eq_one.mpr (w.commutator_pow_index sub bg hx.1 hb mem)))

end InvariantWeight
end CatLib.ProjectiveRep