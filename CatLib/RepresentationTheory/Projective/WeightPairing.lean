/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:29:53 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight

/-! # The commutator pairing on a minimal normal abelian section

The radical of the pairing is invariant under conjugation by G.
Minimality forces the pairing either to be trivial or to have no
nonidentity regular cosets.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight

open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B : Subgroup E} {χ : E → kˣ}

/-- On a minimal normal abelian section B/A the commutator pairing is
trivial or nondegenerate. Neither finiteness nor a characteristic
restriction is needed. -/
theorem pairing_dichotomy (w : InvariantWeight G A χ) (sub : A ≤ B) (le : B ≤ G)
    (norm : G ≤ normalizer (B : Set E)) (ab : ⁅B,B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C) :
    (∀ x ∈ B, ∀ y ∈ B, χ ⁅x,y⁆ = 1) ∨ NoRegularCosets B A χ := by
  have mem {x y : E} (hx : x ∈ B) (hy : y ∈ B) : ⁅x,y⁆ ∈ A :=
    ab (commutator_mem_commutator hx hy)
  let R : Subgroup E := {
    carrier := {y | y ∈ B ∧ ∀ x ∈ B, χ ⁅x,y⁆ = 1}
    one_mem' := ⟨B.one_mem, fun x _ => by rw [commutatorElement_one_right,w.one]⟩
    mul_mem' := by
      rintro y z ⟨hy,ry⟩ ⟨hz,rz⟩
      refine ⟨B.mul_mem hy hz, fun x hx => ?_⟩
      have h : ⁅x,y*z⁆ = ⁅x,y⁆ * conj y ⁅x,z⁆ := by
        rw [commutatorElement_mul_right_eq_mul_conj, conj_apply]
        simp only [mul_assoc]
      rw [h, w.mul (mem hx hy) (w.conj_mem (le hy) (mem hx hz)),
        w.invariant (le hy) (mem hx hz), ry x hx, rz x hx, one_mul]
    inv_mem' := by
      rintro y ⟨hy,ry⟩
      refine ⟨B.inv_mem hy, fun x hx => ?_⟩
      have h : ⁅x,y⁻¹⁆ = conj y⁻¹ ⁅x,y⁆⁻¹ := by
        rw [commutatorElement_inv_right, conj_apply, commutatorElement_inv, inv_inv]
      rw [h, w.invariant (G.inv_mem (le hy)) (A.inv_mem (mem hx hy)),
        w.inv (mem hx hy), ry x hx, inv_one] }
  have low : A ≤ R := fun _ ha => ⟨sub ha, fun _ hx => w.commutator (le hx) ha⟩
  have high : R ≤ B := fun _ h => h.1
  have normal : G ≤ normalizer (R : Set E) := by
    apply le_normalizer_iff.mpr
    intro g hg y hy
    have stable {g t : E} (hg : g ∈ G) (ht : t ∈ B) : conj g t ∈ B :=
      (mem_normalizer_iff.mp (norm hg) t).mp ht
    refine ⟨stable hg (high hy), fun x hx => ?_⟩
    have hx' := stable (G.inv_mem hg) hx
    have eq := w.invariant hg (mem hx' (high hy))
    rw [map_commutatorElement, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at eq
    exact eq.trans (hy.2 _ hx')
  rcases low.eq_or_lt with eq | lt
  · right
    intro y hy reg
    rw [eq]
    exact ⟨hy,fun x hx => reg x hx (mem hx hy)⟩
  · exact Or.inl fun x hx y hy => (minimal R normal lt high hy).2 x hx

end CatLib.ProjectiveRep.InvariantWeight
