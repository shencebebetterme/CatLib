/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:01:33 +08:00
-/
module

public import CatLib.GroupTheory.FourLetters.Square
public import CatLib.GroupTheory.FourLetters.Corestriction
public import CatLib.GroupTheory.OrderEight.DihedralPair

/-! # Detecting the Schur multipliers of S₄ and A₄ on the double transpositions -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ScalarCocycle
open scoped IsMulCommutative

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]

theorem symm_detects : Detects k X Y := by
  let := rootableByUnitsOfIsAlgClosed k
  have d : Detects k a b := (Dihedral.detects_pair k (n := 2) 0).transport iso
  refine ⟨xy,yy,?_,?_⟩
  · intro j t
    apply Transfer.trivial L (Subgroup.zpowers C)
    · have e := (Subgroup.zpowers C).card_mul_index
      rw [Nat.card_zpowers,orderC,cardS] at e
      rw [index,show (Subgroup.zpowers C).index = 8 by omega]
      decide
    · apply d.trivial
      change j.val a b = j.val b a
      rwa [val_a,val_b]
  · obtain ⟨j,n⟩ := d.witness
    refine ⟨Transfer.corestrict L j,fun t => ?_⟩
    have hx : X ∈ V := symm.hx
    have hy : Y ∈ V := symm.hy
    have r := Transfer.commutator L j (t := -1) (fun g => sub (conj_in hx g))
      (fun g => sub (conj_in hy g)) (fun g => ratio_basis d
        (Subtype.ext (by rw [Subgroup.coe_mul,val_a,xx]; rfl)) j n
        (basis hx (by decide) g) (basis hy (by decide) g) (fun e =>
          (by decide : X ≠ Y) (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))))
    rw [index,show ratio (Transfer.corestrict L j) X Y = 1 from div_eq_one.mpr t] at r
    have z := congrArg Units.val r
    norm_num at z

theorem Frame.detects {G : Type} [Group G] [Finite G] (d : Frame G) (size : Nat.card G = 12) :
    Detects k d.x d.y := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨j,n⟩ := (symm_detects k).witness
  refine ⟨d.inj (by rw [map_mul,map_mul,d.fx,d.fy,xy]),
    d.inj (by rw [map_mul,map_one,d.fy,yy]),?_,along d.f j,?_⟩
  · intro u t
    apply Transfer.trivial d.H (Subgroup.zpowers d.c)
    · have e := (Subgroup.zpowers d.c).card_mul_index
      have h := d.H.card_mul_index
      rw [d.card,size] at h
      rw [Nat.card_zpowers,← orderOf_injective d.f d.inj,d.fc,orderC,size] at e
      rw [show d.H.index = 3 by omega,show (Subgroup.zpowers d.c).index = 4 by omega]
      decide
    · have p (x : d.H) : x=1 ∨ x=⟨_,d.hx⟩ ∨ x=⟨_,d.hy⟩ ∨
          x=(⟨_,d.hx⟩ : d.H)*⟨_,d.hy⟩ := by
        simp only [Subtype.ext_iff,Subgroup.coe_one,Subgroup.coe_mul]
        exact (d.mem_iff _).mp x.property
      exact klein_trivial p (along d.H.subtype u) t
  · change j.val (d.f d.x) (d.f d.y) ≠ j.val (d.f d.y) (d.f d.x)
    rwa [d.fx,d.fy]

theorem alt_detects : Detects k alt.x alt.y := alt.detects k cardA

end CatLib.FourLetters