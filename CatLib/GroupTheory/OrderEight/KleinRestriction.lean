/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:27:35 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.CommutingPair

/-! # Restriction to a Klein four subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {G H k : Type} [Group G] [CommGroup H] [Field k]

variable (f : H →* G)

theorem along_congr {a b : scalarCocycles G kˣ} (e : classes _ _ a = classes _ _ b) :
    classes _ _ (along f a) = classes _ _ (along f b) := by
  obtain ⟨s,h⟩ := (classes_eq_iff a b).mp e
  apply (classes_eq_iff _ _).mpr
  refine ⟨s ∘ f,fun x y => ?_⟩
  simp only [Function.comp_apply,map_mul]
  exact h _ _

def restriction : ScalarH2 G kˣ →* ScalarH2 H kˣ := by
  let r (x : ScalarH2 G kˣ) := Function.surjInv classes_surjective x
  have e (x) : classes G kˣ (r x) = x := Function.surjInv_eq classes_surjective x
  refine MonoidHom.mk' (fun x => classes _ _ (along f (r x))) ?_
  intro x y
  rw [← map_mul]
  exact along_congr f (show classes _ _ (r (x*y)) = classes _ _ (r x*r y) by rw [map_mul,e,e,e])

theorem restriction_apply (j : scalarCocycles G kˣ) :
    restriction f (classes _ _ j) = classes _ _ (along f j) :=
  along_congr f (Function.surjInv_eq classes_surjective _)

variable [RootableBy kˣ ℕ]

theorem klein_trivial {x y : H} (exh : ∀ h : H, h=1 ∨ h=x ∨ h=y ∨ h=x*y)
    (j : scalarCocycles H kˣ) (e : j.val x y = j.val y x) : classes _ _ j = 1 := by
  rw [← map_one (classes H kˣ),← pairing_eq_iff]
  have a : (pairing j).val x y = 1 := div_eq_one.mpr e.symm
  have b : (pairing j).val y x = 1 := div_eq_one.mpr e
  apply Subtype.ext
  refine MonoidHom.ext fun u => MonoidHom.ext fun v => ?_
  have z : (pairing (1 : scalarCocycles H kˣ)).val u v = 1 := div_self' _
  rw [z]
  have d (l : H) : (pairing j).val l l = 1 := (pairing j).property l
  rcases exh u with rfl|rfl|rfl|rfl <;> rcases exh v with rfl|rfl|rfl|rfl <;>
    simp [map_mul,MonoidHom.mul_apply,a,b,d]

variable {f} {x y : H}
theorem Detects.restrict (t : Detects k (f x) (f y))
    (exh : ∀ h : H, h=1 ∨ h=x ∨ h=y ∨ h=x*y) (sq : y*y=1) :
    Detects k x y := by
  obtain ⟨j,n⟩ := t.witness
  exact ⟨mul_comm _ _,sq,klein_trivial exh,along f j,n⟩

theorem Detects.bijective (t : Detects k (f x) (f y))
    (exh : ∀ h : H, h=1 ∨ h=x ∨ h=y ∨ h=x*y) (sq : y*y=1) :
    Function.Bijective (restriction (k := k) f) := by
  have finite := Nat.finite_of_card_ne_zero (show Nat.card (ScalarH2 H kˣ) ≠ 0 by
    rw [(t.restrict exh sq).card]; decide)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨(injective_iff_map_eq_one _).mpr ?_,t.card.trans (t.restrict exh sq).card.symm⟩
  intro c h
  obtain ⟨j,rfl⟩ := classes_surjective c
  rw [restriction_apply] at h
  exact t.trivial j (symmetric_of_one (along f j) (mul_comm x y) h)

end CatLib.ScalarCocycle