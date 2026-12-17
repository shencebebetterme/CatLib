/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:22:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import Mathlib.GroupTheory.OrderOfElement

/-! # Pure braids and finite exponents of scalar characters

Killing the squares of the Artin generators recovers the symmetric
group. On any subgroup containing the pure braids, a scalar character
of bounded order on the conjugate squares has bounded order everywhere.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid

variable {n : ℕ}

def squares (n : ℕ) : Set (GroupOn n) := Set.range fun i => generator n i ^ 2

theorem squares_le (n : ℕ) :
    Subgroup.normalClosure (squares n) ≤ (endpointPerm n).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  change endpointPerm n (generator n i ^ 2) = 1
  rw [map_pow,endpointPerm,lift_generator,pow_two]
  exact (AdjacentRelations.transposition_relations n).square i.val (by omega)

theorem pure_eq (n : ℕ) :
    (endpointPerm n).ker = Subgroup.normalClosure (squares n) := by
  refine le_antisymm ?_ (squares_le n)
  let q := QuotientGroup.mk' (Subgroup.normalClosure (squares n))
  let f := fun i : ℕ => if h : i+1 < n then q (generator n ⟨i,by omega⟩) else 1
  have hf : AdjacentRelations n f := by
    constructor
    · intro i hi
      unfold f
      rw [dite_eq_left hi,← pow_two,← map_pow]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Subgroup.subset_normalClosure ⟨_,rfl⟩
    · intro i hi
      let a : Fin (n-1) := ⟨i,by omega⟩
      let b : Fin (n-1) := ⟨i+1,by omega⟩
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
        (x := FreeGroup.of a * FreeGroup.of b * FreeGroup.of a)
        (y := FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)
        (Relation.adjacent a b rfl)
      simp only [f,dite_eq_left hi,dite_eq_left (show i+1<n by omega)]
      simpa only [generator,PresentedGroup.of,map_mul] using congrArg q e
    · intro i j hij hj
      let a : Fin (n-1) := ⟨i,by omega⟩
      let b : Fin (n-1) := ⟨j,by omega⟩
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
        (x := FreeGroup.of a * FreeGroup.of b) (y := FreeGroup.of b * FreeGroup.of a)
        (Relation.distant a b hij)
      simp only [f,dite_eq_left hj,dite_eq_left (show i+1<n by omega)]
      simpa only [generator,PresentedGroup.of,map_mul] using congrArg q e
  have eq : hf.extension.comp (endpointPerm n) = q := by
    apply PresentedGroup.ext
    intro i
    change hf.extension (endpointPerm n (generator n i)) = q (generator n i)
    rw [endpointPerm,lift_generator,hf.extension_transposition _ (by omega)]
    exact dite_eq_left (by omega)
  intro b hb
  apply (QuotientGroup.eq_one_iff _).mp
  change q b = 1
  rw [← eq,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hb,map_one]

def twoStrandTwists (n : ℕ) := Group.conjugatesOfSet (squares n)

/-- A twist about any pair of strands is pure. -/
theorem twoStrandTwists_pure : twoStrandTwists n ⊆ ↑(endpointPerm n).ker := by
  rw [pure_eq]
  exact Subgroup.conjugatesOfSet_subset_normalClosure

variable {H : Subgroup (GroupOn n)} {M : Type*} [CommMonoid M]

theorem scalar_pure (hH : (endpointPerm n).ker ≤ H) (δ : H →* M) {r : ℕ}
    (ht : ∀ g : H, g.val ∈ twoStrandTwists n → δ g ^ r = 1)
    (b : H) (hb : endpointPerm n b.val = 1) : δ b ^ r = 1 := by
  let K := (δ^r).ker
  have h : (endpointPerm n).ker ≤ K.map H.subtype := by
    rw [pure_eq,Subgroup.normalClosure,Subgroup.closure_le]
    intro a ha
    let g : H := ⟨a,hH (twoStrandTwists_pure ha)⟩
    refine ⟨g,?_,rfl⟩
    exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.pow_apply]; exact ht g ha)
  obtain ⟨a,ha,he⟩ := h (MonoidHom.mem_ker.mpr hb)
  have hab : a = b := Subtype.ext he
  subst a
  rw [← MonoidHom.pow_apply]
  exact MonoidHom.mem_ker.mp ha

theorem scalar_exponent (hH : (endpointPerm n).ker ≤ H) (δ : H →* M) {r : ℕ}
    (ht : ∀ g : H, g.val ∈ twoStrandTwists n → δ g ^ r = 1)
    (b : H) : δ b ^ (Nat.card (Equiv.Perm (Fin n)) * r) = 1 := by
  rw [pow_mul,← map_pow]
  apply scalar_pure hH δ ht
  change endpointPerm n (b.val ^ _) = 1
  rw [map_pow,pow_card_eq_one']

end CatLib.ArtinBraid
