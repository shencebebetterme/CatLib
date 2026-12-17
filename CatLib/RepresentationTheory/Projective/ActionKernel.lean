/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:00:06 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.OddSection

/-! # The action kernel on a coprime section

For the action of P/A on K/A, let L be the inverse image in P of the
kernel. This subgroup is stable under the normalizer of P. If the two
indices are coprime, its commutators with K have trivial weight, since
each such scalar has order dividing both indices.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
    (w : InvariantWeight G A χ)

include w

/-- The commutator weight of commuting cosets in sections of coprime
indices is trivial. Neither section has to be abelian. -/
theorem scalar_of_coprime_indices (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (cop : Nat.Coprime (A.relIndex P) (A.relIndex K))
    {z b : E} (hz : z ∈ P) (hb : b ∈ K) (mem : ⁅z,b⁆ ∈ A) : χ ⁅z,b⁆ = 1 := by
  have inv : ⁅b,z⁆ ∈ A := commutatorElement_inv z b ▸ A.inv_mem mem
  have pow := w.commutator_pow_index ap pg (kg hb) hz inv
  rw [← commutatorElement_inv z b, w.inv mem, inv_pow, inv_eq_one] at pow
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one pow)
    (orderOf_dvd_of_pow_eq_one (w.commutator_pow_index ak kg (pg hz) hb mem)))

/-- The action kernel in P, with its defining criterion and its
normalizer and character properties. -/
theorem exists_action_kernel {p n : ℕ} [hp : Fact p.Prime]
    (ak : A ≤ K) (kg : K ≤ G) (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (ap : A ≤ P) (pg : P ≤ G) (inter : K ⊓ P = A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    ∃ L : Subgroup E, A ≤ L ∧ L ≤ P ∧ G ⊓ normalizer (P : Set E) ≤ normalizer (L : Set E) ∧
      (∀ z ∈ P, z ∈ L ↔ ∀ b ∈ K, ⁅z,b⁆ ∈ A) ∧
      (∀ z ∈ L, ∀ b ∈ K, χ ⁅z,b⁆ = 1) := by
  let L : Subgroup E :=
    { carrier := {z | z ∈ P ∧ ∀ b ∈ K, ⁅z,b⁆ ∈ A}
      one_mem' := ⟨P.one_mem, fun b _ => by rw [commutatorElement_one_left]; exact A.one_mem⟩
      mul_mem' := by
        rintro z t ⟨hz, cz⟩ ⟨ht, ct⟩
        refine ⟨P.mul_mem hz ht, fun b hb => ?_⟩
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact A.mul_mem (w.conj_mem (pg hz) (ct b hb)) (cz b hb)
      inv_mem' := by
        rintro z ⟨hz, cz⟩
        refine ⟨P.inv_mem hz, fun b hb => ?_⟩
        have h : ⁅z⁻¹,b⁆ = conj z⁻¹ ⁅z,b⁆⁻¹ := by
          rw [commutatorElement_inv_left, commutatorElement_inv, conj_apply, inv_inv]
        rw [h]
        exact w.conj_mem (G.inv_mem (pg hz)) (A.inv_mem (cz b hb)) }
  have al : A ≤ L := fun _ ha =>
    ⟨(inter.ge ha).2, fun _ hb => ab (commutator_mem_commutator (ak ha) hb)⟩
  have lp : L ≤ P := fun _ hz => hz.1
  have crit (z : E) (hz : z ∈ P) : z ∈ L ↔ ∀ b ∈ K, ⁅z,b⁆ ∈ A :=
    ⟨fun h => h.2, fun c => ⟨hz, c⟩⟩
  refine ⟨L, al, lp, ?_, crit, ?_⟩
  · apply le_normalizer_iff.mpr
    rintro g ⟨hg, hn⟩ z hz
    refine ⟨(mem_normalizer_iff.mp hn z).mp (lp hz), fun b hb => ?_⟩
    have mem : conj g⁻¹ b ∈ K := (mem_normalizer_iff.mp (nk (G.inv_mem hg)) b).mp hb
    have h := w.conj_mem hg ((crit z (lp hz)).mp hz _ mem)
    rw [map_commutatorElement, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    exact h
  · have prime : Nat.Coprime (A.relIndex P) (A.relIndex K) := by
      rw [pp]
      exact (hp.out.coprime_iff_not_dvd.mpr cop).pow_left n
    intro z hz b hb
    exact w.scalar_of_coprime_indices ak kg ap pg prime (lp hz) hb ((crit z (lp hz)).mp hz b hb)

end CatLib.ProjectiveRep.InvariantWeight
