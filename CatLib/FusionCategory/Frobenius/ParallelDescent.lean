/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:22:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelRelations

/-! # Descending through turns of a doubled strand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

open Association (Pure)
variable {P Q : Type} [Group P] [Group Q]
    {z : Fin n} {I : P →* Full r (n+1)} {f : P →* Q}

def Matches (z : Fin n) (I : P →* Full r (n+1)) (f : P →* Q)
    (x : Ordered r n) (y : Q) : Prop :=
  ∃ (b : Pure n) (p : P) (l : ℤ), projection r _ b = x ∧ f p = y ∧
    Reads z (cable r n b.val) (I p * line r (n+1) z ^ l)

namespace Matches
variable {x t : Ordered r n} {y v : Q}

theorem one (z : Fin n) (I : P →* Full r (n+1)) (f : P →* Q) :
    Matches z I f 1 1 :=
  ⟨1,1,0,map_one _,map_one _,by
    rw [Subgroup.coe_one,map_one,map_one,zpow_zero,mul_one]
    exact Reads.one _⟩

variable (central : ∀ p, Commute (line r (n+1) z) (I p))
include central

theorem mul (a : Matches z I f x y) (b : Matches z I f t v) : Matches z I f (x*t) (y*v) := by
  obtain ⟨c,p,l,rfl,rfl,h⟩ := a
  obtain ⟨d,q,k,rfl,rfl,g⟩ := b
  refine ⟨c*d,p*q,l+k,map_mul _ _ _,map_mul _ _ _,?_⟩
  rw [Subgroup.coe_mul,map_mul,map_mul,zpow_add,mul_assoc _ (I q),
    ← mul_assoc (I q),← ((central q).zpow_left l).eq,mul_assoc,← mul_assoc (I p)]
  exact h.mul g

theorem inv (a : Matches z I f x y) : Matches z I f x⁻¹ y⁻¹ := by
  obtain ⟨c,p,l,rfl,rfl,h⟩ := a
  refine ⟨c⁻¹,p⁻¹,-l,map_inv _ _,map_inv _ _,?_⟩
  rw [Subgroup.coe_inv,map_inv,map_inv,zpow_neg,← ((central p).inv_right.zpow_left l).inv_left.eq,← mul_inv_rev]
  exact h.inv

/-- A turn which also comes from the target subgroup lies in its center.
Only the image under `f` needs to kill central elements. -/
theorem unique_one (i : Injective I) (kill : ∀ p, (∀ q, Commute q p) → f p = 1)
    (a : Matches z I f 1 y) : y = 1 := by
  obtain ⟨c,p,l,e,rfl,h⟩ := a
  obtain ⟨k,w⟩ := relations_turn r n ((QuotientGroup.eq_one_iff _).mp e) z
  have t : I p = line r (n+1) z ^ k * (line r (n+1) z ^ l)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr (h.unique w)
  apply kill
  intro q
  apply i
  rw [map_mul,map_mul,t]
  exact (((central q).zpow_left k).mul_left ((central q).zpow_left l).inv_left).symm.eq

theorem descend (i : Injective I) (kill : ∀ p, (∀ q, Commute q p) → f p = 1)
    (D : Subgroup (Ordered r n))
    (gen : ∀ L : Subgroup D, (∀ x : D, (∃ y, Matches z I f x.val y) → x ∈ L) → ⊤ ≤ L) :
    ∃ q : D →* Q, ∀ x : D, ∀ y, Matches z I f x.val y → q x = y := by
  let L : Subgroup D := {
    carrier := {x | ∃ y, Matches z I f x.val y}
    one_mem' := ⟨1,one z I f⟩
    mul_mem' := by
      rintro x t ⟨y,a⟩ ⟨v,b⟩
      exact ⟨_,mul central a b⟩
    inv_mem' := by
      rintro x ⟨y,a⟩
      exact ⟨_,inv central a⟩ }
  have cover : ∀ x : D, ∃ y, Matches z I f x.val y :=
    fun x => gen L (fun _ h => h) (Subgroup.mem_top x)
  choose q h using cover
  have u (x : D) (y : Q) (a : Matches z I f x.val y) : q x = y := by
    have p := mul central (h x) (inv central a)
    rw [mul_inv_cancel] at p
    exact mul_inv_eq_one.mp (unique_one central i kill p)
  exact ⟨⟨⟨q,u 1 _ (one z I f)⟩,fun x y => u _ _ (mul central (h x) (h y))⟩,u⟩

end Matches

end Double

end CatLib.Frobenius.Growth
