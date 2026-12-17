/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:40:20 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.PairedNorm
public import CatLib.GroupTheory.RelativeFrattini

/-! # The norm on a fixed-point-free central section

Here T supplements A in P, and the fixed points of P/A on B/A are
trivial. Both products over the T-orbit of any element of B lie in A.
An element of the normalizer of T preserving the coset thus has its
commutator character killed by twice the order of T.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace InvariantWeight

variable [Finite E] {P T : Subgroup E} (w : InvariantWeight G A χ)
    (bg : B ≤ G) (pg : P ≤ G) (nb : G ≤ normalizer (B : Set E))
    (ab : ⁅B,B⁆ ≤ A) (prod : A ⊔ T = P)
    (fixed : B ⊓ (G ⊓ normalizer (P : Set E)) = A)

include w bg prod fixed in
/-- Fixed modulo A under the supplement is the same as fixed modulo
A under all of P. -/
theorem mem_of_fixed_mod {y : E} (hy : y ∈ B) (fix : ∀ t : T, ⁅t.val, y⁆ ∈ A) :
    y ∈ A := by
  have le : P.map (conj y) ≤ P := by
    rw [← prod, Subgroup.map_sup, mem_normalizer_iff_map_conj_eq.mp (w.normal (bg hy))]
    refine sup_le le_sup_left ?_
    rintro _ ⟨t, ht, rfl⟩
    change conj y t ∈ A ⊔ T
    rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv]
    exact (A ⊔ T).mul_mem (mem_sup_left (A.inv_mem (fix ⟨t,ht⟩))) (mem_sup_right ht)
  have eq := Subgroup.eq_of_le_of_card_ge le
    (card_map_of_injective (f := (conj y).toMonoidHom) (K := P) (conj y).injective).ge
  rw [← fixed]
  exact ⟨hy, bg hy, mem_normalizer_iff_map_conj_eq.mpr eq⟩

include w bg pg nb ab prod fixed

/-- The paired norm kills the square of the commutator scalar up to
the order of the supplement. -/
theorem commutator_paired_power {x b : E} (hx : x ∈ G)
    (xn : x ∈ normalizer (T : Set E)) (hb : b ∈ B) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ ^ (Nat.card T * 2) = 1 := by
  classical
  let := Fintype.ofFinite T
  have tg : T ≤ G := (le_sup_right.trans prod.le).trans pg
  let f : T → B := fun t => ⟨conj t.val b, (mem_normalizer_iff.mp (nb (tg t.property)) _).mp hb⟩
  let e : T ≃ T := (T.normalizerMonoidHom ⟨x, xn⟩).toEquiv
  have step (t : T) :
      WeightFactor A χ (conj x (f t).val) (f (e t)).val (χ ⁅x,b⁆) := by
    let y := (e t).val
    have hy := tg (e t).property
    refine ⟨_, w.conj_mem hy mem, w.invariant hy mem, ?_⟩
    change conj x (conj t.val b) = conj y ⁅x,b⁆ * conj y b
    rw [← map_mul, ← conj_eq_commutatorElement_mul, ← MulAut.mul_apply, ← map_mul,
      ← MulAut.mul_apply, ← map_mul]
    rw [show y * x = x * t.val from inv_mul_cancel_right _ _]
  let l := Finset.univ.toList.map f
  have fix (u : T) : ⁅u.val,l.prod.val⁆ ∈ A ∧ ⁅u.val,l.reverse.prod.val⁆ ∈ A := by
    apply w.paired_mem bg ab f (Equiv.mulLeft u)
    intro t
    change conj u.val (conj t.val b) = conj (u.val * t.val) b
    rw [map_mul, MulAut.mul_apply]
  rw [Nat.card_eq_fintype_card]
  exact w.paired_power bg ab f e hx step
    ⟨w.mem_of_fixed_mod bg prod fixed l.prod.property (fun u => (fix u).1),
      w.mem_of_fixed_mod bg prod fixed l.reverse.prod.property (fun u => (fix u).2)⟩

end InvariantWeight
end CatLib.ProjectiveRep
