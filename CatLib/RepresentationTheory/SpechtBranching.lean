/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:44:48 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBottomCorner
public import CatLib.RepresentationTheory.SpechtFirstVector
public import CatLib.RepresentationTheory.YoungPadding

/-! # The first occurrence rule for tensor powers of the permutation representation

The smallest tensor degree where a partition `p` of `n` occurs is its depth.
In that degree a Young projector on the positions pairs nontrivially with
the color projector precisely for the tail of `p`. Its simultaneous image
has dimension one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra Classical
variable (k : Type) [Field k] [CharZero k] {n : ℕ} (p : Nat.Partition n)
local notation "G" => Perm (Fin (depth p))

/-- The joint image embeds into the smaller group algebra by restriction
after symmetrizing in the rows. -/
def jointRestriction (q : Nat.Partition (depth p)) :
    LinearMap.range (joint k p q) →ₗ[k] k[G] :=
  (rowRestriction k p).comp (LinearMap.range (joint k p q)).subtype

theorem jointRestriction_injective (q : Nat.Partition (depth p)) :
    Function.Injective (jointRestriction k p q) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨_,v,rfl⟩ h
  exact Subtype.ext (rowRestriction_faithful k p (joint_fixed_color k p q v) h)

theorem joint_zero_of_ne {q : Nat.Partition (depth p)} (h : q ≠ tail p) :
    joint k p q = 0 := by
  apply LinearMap.ext
  intro v
  apply rowRestriction_faithful k p (joint_fixed_color k p q v)
  obtain ⟨a,ha⟩ := joint_corner k p q v
  exact ha.trans (orthogonal k h a)

theorem joint_ne_zero_iff (q : Nat.Partition (depth p)) :
    joint k p q ≠ 0 ↔ q = tail p := by
  constructor
  · exact fun h => Classical.byContradiction fun ne => h (joint_zero_of_ne k p ne)
  · rintro rfl
    exact joint_ne_zero_tail k p

theorem joint_rank_tail : Module.finrank k (LinearMap.range (joint k p (tail p))) = 1 := by
  let J := joint k p (tail p)
  let F := jointRestriction k p (tail p)
  have inj : Function.Injective F := jointRestriction_injective k p _
  have line (x : LinearMap.range J) : ∃ c : k, F x = c • projector k (tail p) := by
    obtain ⟨_,v,rfl⟩ := x
    obtain ⟨a,h⟩ := joint_corner k p (tail p) v
    obtain ⟨c,hc⟩ := projector_corner k (tail p) a
    exact ⟨c,h.trans hc⟩
  obtain ⟨v,hv⟩ : ∃ v, J v ≠ 0 := by
    by_contra! h
    exact joint_ne_zero_tail k p (LinearMap.ext h)
  let x : LinearMap.range J := ⟨J v,v,rfl⟩
  have hx : x ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := line x
  have nz : c ≠ 0 := by
    intro h
    apply hx
    apply inj
    rw [hc,h,zero_smul,map_zero]
  apply (finrank_eq_one_iff_of_nonzero' _ hx).mpr
  intro y
  obtain ⟨d,hd⟩ := line y
  exact ⟨d/c,inj (by rw [map_smul,hc,hd,smul_smul,div_mul_cancel₀ _ nz])⟩

theorem joint_rank (q : Nat.Partition (depth p)) :
    Module.finrank k (LinearMap.range (joint k p q)) = if q = tail p then 1 else 0 := by
  by_cases h : q = tail p
  · rw [ite_eq_left h,h,joint_rank_tail]
  · rw [ite_eq_right h,joint_zero_of_ne k p h,LinearMap.range_zero,finrank_bot]

theorem isLeast_occurrence : IsLeast {r : ℕ | ∃ q : Nat.Partition r, joint k p q ≠ 0} (depth p) := by
  refine ⟨⟨tail p,joint_ne_zero_tail k p⟩,?_⟩
  rintro r ⟨q,h⟩
  exact joint_ne_zero_le h

end CatLib.Specht
