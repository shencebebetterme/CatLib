/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:43 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.PairingRadical
public import CatLib.GroupTheory.SolvableRadical
public import CatLib.GroupTheory.CharacterIndex

/-! # Minimal normal subgroups and solvable inertia groups

If the commutator pairing between A and its centralizer separates the
elements of A, it supplies |A| distinct linear characters of the
centralizer. A subgroup on which all these characters vanish therefore
has relative index at least |A|.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

variable {k G : Type*} [Field k] [Group G] [Finite G]

export CatLib (card_le_index_of_characters)

variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]
include X

/-- In a nonsolvable ambient group with solvable centralizer and
solvable subgroup J of index at most |A|, symmetry on C ∩ J already
forces symmetry on all of C. -/
theorem symmetric_centralizer (A : Subgroup G) [A.Normal]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (J : Subgroup G) [Group.IsSolvable J] (ns : ¬ Group.IsSolvable G)
    (bd : J.index ≤ Nat.card A) (cs : Group.IsSolvable (centralizer (A : Set G)))
    (sym : ∀ z : G, z ∈ centralizer (A : Set G) → z ∈ J → ∀ a : A, ψ z a = ψ a z) :
    ∀ z : G, z ∈ centralizer (A : Set G) → ∀ a : A, ψ z a = ψ a z := by
  let C := centralizer (A : Set G)
  have comm : A ≤ centralizer (C : Set G) := le_centralizer_iff.mpr le_rfl
  rcases X.pairing_with_minimal A C minimal comm with h | sep
  · exact fun z hz => h ⟨z,hz⟩
  let χ (i : A) := X.commutatorCharacter C i
    (fun z => (mem_centralizer_iff.mp z.2 _ i.2).symm)
  have inj : Function.Injective χ := by
    intro i j e
    by_contra ne
    obtain ⟨z, nz⟩ := sep i j ne
    exact nz (DFunLike.congr_fun e z)
  have low : Nat.card A ≤ J.relIndex C := by
    apply card_le_index_of_characters χ inj (J.subgroupOf C)
    intro i z hz
    exact div_eq_one.mpr (sym z z.2 hz i)
  -- The orbit of C on the cosets of J has size at least the full
  -- index. Hence J and C generate G, which contradicts solvability.
  have rel : J.relIndex C ≤ J.relIndex (J ⊔ C) :=
    relIndex_le_of_le_right le_sup_right index_ne_zero_of_finite
  have full : J ⊔ C = ⊤ := by
    by_contra proper
    have pos : 0 < J.relIndex (J ⊔ C) := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have strict := Nat.mul_lt_mul_of_pos_left (one_lt_index_of_ne_top proper) pos
    rw [mul_one, relIndex_mul_index le_sup_left] at strict
    exact strict.not_ge (bd.trans (low.trans rel))
  have sol := solvable_sup J C
  rw [full] at sol
  exact (ns (Group.isSolvable_of_surjective
    (f := (Subgroup.topEquiv : _ ≃* G).toMonoidHom) Subgroup.topEquiv.surjective)).elim

end CatLib.ProjectiveRep
