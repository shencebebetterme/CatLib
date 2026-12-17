/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:37:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MotionNormal

/-! # When the twist enclosing two consecutive marks is central

The motions of those marks commute in the image. For interleaved
endpoints this is the rotated five-point relation with one central
diagonal. For the opposite order it follows by separation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open OrderedCover Hexagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {G : Type} [Group G]
    (f : Pure w →* G) {p q r : Fin (n+1)}
local notation "F" => Fin (n+1)
local notation "T" => chord w

private theorem orders (a : Gap p q) (b : Gap q r) {k l : F} (_neq : p ≠ r)
    (kr : k ≠ r) (lp : l ≠ p) (cross : ¬ Circle p q r k l) :
    Apart k p l q ∧ Apart k p l r ∧ Apart k q l q ∧ Apart k q l r := by
  unfold Circle at cross
  unfold Apart
  rcases a with ⟨a,h⟩|⟨a,h⟩ <;> rcases b with ⟨b,g⟩|⟨b,g⟩
  all_goals
    have := h k
    have := h l
    have := g k
    have := g l
    have := h r
    have := g p
    refine ⟨?_,?_,?_,?_⟩ <;> grind (splits := 16)

private theorem side {x y i j : F} (a : Gap x y) : Apart x y i j := by
  unfold Apart
  rcases a with ⟨_,h⟩|⟨_,h⟩ <;> have := h i <;> have := h j <;> grind

theorem adjacent (a : Gap p q) (b : Gap q r) (neq : p ≠ r)
    (cent : Central (f (T p r))) (k l : F) :
    Commute (f (step w p q k)) (f (step w q r l)) := by
  simp only [step,map_mul,map_inv]
  by_cases kr : k = r
  · rw [kr,swap w r p,swap w r q]
    exact (cent _).mul_left ((((separated w (side b)).map f).mul_right
      ((separated w (side b)).map f).inv_right).inv_left)
  by_cases lp : l = p
  · rw [lp]
    exact ((((separated w (side a)).map f).mul_right
      ((separated w (side a)).map f).inv_right).symm).mul_right (cent _).symm.inv_right
  by_cases h : Circle p q r k l
  · have e := (cyclic w h).2.2.2.2.2.map f
    simp only [map_mul,map_inv] at e
    have t := (e.mul_left (cent _)).mul_right (cent _).symm
    rw [inv_mul_cancel_right,inv_mul_cancel_right] at t
    rw [swap w k p,swap w k q,swap w l q,swap w l r]
    simpa only [mul_inv_rev,inv_inv] using t.inv_right
  obtain ⟨x,y,z,t⟩ := orders a b neq kr lp h
  exact (((separated w x).map f).mul_right ((separated w y).map f).inv_right).mul_left
    ((((separated w z).map f).mul_right ((separated w t).map f).inv_right).inv_left)

theorem commute_moving (a : Gap p q) (b : Gap q r) (neq : p ≠ r)
    (cent : Central (f (T p r))) {g : Pure w} (hg : g ∈ moving w p q) (l : F) :
    Commute (f g) (f (step w q r l)) := by
  have le : moving w p q ≤ (Subgroup.centralizer {f (step w q r l)}).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    exact Subgroup.mem_centralizer_iff.mpr (by
      rintro _ (e : _ ∈ ({f (step w q r l)} : Set G))
      rw [Set.mem_singleton_iff] at e
      rw [e]
      exact (adjacent f a b neq cent k l).symm.eq)
  exact (Subgroup.mem_centralizer_iff.mp (le hg) _ (Set.mem_singleton _)).symm

end CatLib.Frobenius.External.Motion
