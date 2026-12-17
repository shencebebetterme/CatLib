/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:52:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RollCuts
public import CatLib.FusionCategory.Frobenius.FiveBoundary

/-! # Packet exchanges in the ordered quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}

theorem reorder_mul (a b : GroupOn n) (x : Ordered r n) :
    reorder r a (reorder r b x) = reorder r (a*b) x := by
  obtain ⟨g,rfl⟩ := projection_surjective r _ x
  apply congrArg (projection r (endpointPerm n).ker)
  apply Subtype.ext
  change a * (b * g.val * b⁻¹) * a⁻¹ = a*b * g.val * (a*b)⁻¹
  simp only [mul_inv_rev,mul_assoc]

theorem map_reorder (a b : GroupOn n) (S : Finset ℕ) :
    (orderedMoving r b S).map (reorder r a) = orderedMoving r (a*b) S := by
  rw [orderedMoving,MonoidHom.map_closure,orderedMoving]
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨_,⟨i,hi,j,hj,h,rfl⟩,rfl⟩
    exact ⟨i,hi,j,hj,h,(reorder_mul a b _).symm⟩
  · rintro ⟨i,hi,j,hj,h,rfl⟩
    exact ⟨_,⟨i,hi,j,hj,h,rfl⟩,reorder_mul a b _⟩

theorem map_reorder_one (a : GroupOn n) (S : Finset ℕ) :
    (orderedMoving r 1 S).map (reorder r a) = orderedMoving r a S := by
  rw [map_reorder,mul_one]

theorem moving_le_iff (K : Subgroup (Ordered r n)) (a : GroupOn n)
    (ok : ∀ u ∈ S, u ≤ n) :
    orderedMoving r a S ≤ K ↔ Covers (strand n)
      (((K.comap (projection r (endpointPerm n).ker)).map (endpointPerm n).ker.subtype).comap
        (MulAut.conj a).toMonoidHom) S := by
  rw [orderedMoving,Subgroup.closure_le]
  constructor
  · intro h u hu v hv uv
    rcases uv.eq_or_lt with rfl|lt
    · simp [twist]
    rw [← between_val lt (ok _ hv)]
    exact ⟨reorderPure a (between n u v),h ⟨u,hu,v,hv,lt,rfl⟩,rfl⟩
  · rintro h _ ⟨u,hu,v,hv,lt,rfl⟩
    have m := h u hu v hv lt.le
    rw [← between_val lt (ok _ hv)] at m
    obtain ⟨g,hg,eq⟩ := m
    have e : g = reorderPure a (between n u v) := Subtype.ext eq
    subst g
    exact hg

theorem exchange_moving (r : ℕ) {i l m : ℕ}
    (hi : i ∈ U) (hj : i+l+m ∈ U) (out : ∀ u ∈ U, u ≤ i ∨ i+l+m ≤ u)
    (bound : ∀ u ∈ U, u ≤ n) :
    orderedMoving r (roll (strand n) i l m) (insert (i+l) U) =
      orderedMoving r 1 (insert (i+m) U) := by
  have h := bound _ hj
  have k (t : ℕ) (ht : t ≤ n) : ∀ u ∈ insert t U, u ≤ n := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|a
    · exact ht
    · exact bound _ a
  suffices ∀ K : Subgroup (Ordered r n),
      orderedMoving r (roll (strand n) i l m) (insert (i+l) U) ≤ K ↔
      orderedMoving r 1 (insert (i+m) U) ≤ K from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro K
  rw [moving_le_iff _ _ (k _ (by omega)),moving_le_iff _ _ (k _ (by omega)),
    roll_covers (strand_artin n) _ hi hj out bound]
  simp [Covers]

theorem rotate_moving (r : ℕ) {i l m p : ℕ}
    (hi : i ∈ U) (hj : i+l+m+p ∈ U) (out : ∀ u ∈ U, u ≤ i ∨ i+l+m+p ≤ u)
    (bound : ∀ u ∈ U, u ≤ n) :
    orderedMoving r (roll (strand n) i l (m+p)) (insert (i+l) (insert (i+l+m) U)) =
      orderedMoving r 1 (insert (i+m) (insert (i+m+p) U)) := by
  have h := bound _ hj
  have a := exchange_moving (n := n) (i := i) (U := insert (i+l+m) U) (l := l) (m := m) r
    (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self _ U)
    (by simp only [Finset.mem_insert]; grind) (by simp only [Finset.mem_insert]; grind)
  have b := exchange_moving (n := n) (i := i+m) (l := l) (m := p) r
    (Finset.mem_insert_self _ U) (Finset.mem_insert_of_mem (by
      rw [show i+m+l+p = i+l+m+p by omega]; exact hj))
    (by simp only [Finset.mem_insert]; grind) (by simp only [Finset.mem_insert]; grind)
  rw [roll_add,← map_reorder,a,Finset.insert_comm,show i+l+m = i+m+l by omega,
    map_reorder_one,b,Finset.insert_comm]

theorem moving_inverse {a : GroupOn n}
    (e : orderedMoving r a S = orderedMoving r 1 T) :
    orderedMoving r a⁻¹ T = orderedMoving r 1 S := by
  rw [← map_reorder_one,← e,map_reorder,inv_mul_cancel]

end CatLib.Frobenius.External
