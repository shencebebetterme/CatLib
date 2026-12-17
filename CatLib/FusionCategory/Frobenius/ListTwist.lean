/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:10:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayoutTwist

/-! # All twists between cuts of a flattened list of disks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}


namespace Slots

variable {J : Type*} (D : J → C) (L : ∀ j, Layout F (D j))
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)

local notation "M" => assemble D L
local notation "θ" => t.θ.hom.app

/-- The categorical operator on the middle sublist, in the original parentheses. -/
def turn (u v z : List J) : obj D (u ++ (v ++ z)) ⟶ obj D (u ++ (v ++ z)) :=
  (cut D u (v ++ z)).hom ≫
    ((cut D v z).hom ≫ obj D z ◁ θ (obj D v) ≫ (cut D v z).inv) ▷ obj D u ≫
    (cut D u (v ++ z)).inv

include ht in
theorem turn_acts (u v z : List J) :
    (M (u ++ (v ++ z))).Acts (M u).size (M v).size (turn D t u v z) := by
  unfold turn
  rw [cut_assemble,cut_assemble]
  have h := (Layout.suffix t ht (M z) (M v)).pre (cut D v z)
  simpa only [Nat.add_zero] using (h.front (M u)).pre (cut D u (v ++ z))

inductive Turn : (w : List J) → (obj D w ⟶ obj D w) → Prop where
  | interval (u v z : List J) : Turn (u ++ (v ++ z)) (turn D t u v z)

include ht in
theorem act_of_offsets (w : List J) {x y : ℕ} (hx : Offset D L w x) (hy : Offset D L w y)
    (xy : x < y) :
    ∃ g, Turn D t w g ∧ (M w).Acts x (y-x) g := by
  obtain ⟨u,v,z,rfl,hu,hv⟩ := offsets D L hx hy xy
  have h := turn_acts D L t ht u v z
  rw [hu,hv] at h
  exact ⟨_,.interval u v z,h⟩

include ht in
theorem offsets_of_turn {w : List J} {g : obj D w ⟶ obj D w} (h : Turn D t w g) :
    ∃ x y, Offset D L w x ∧ Offset D L w y ∧ x ≤ y ∧ (M w).Acts x (y-x) g := by
  cases h with
  | interval u v z =>
    refine ⟨(M u).size,(M v).size+(M u).size,⟨u,_,rfl,rfl⟩,
      ⟨u++v,z,(List.append_assoc ..).symm,size_append D L u v⟩,by omega,?_⟩
    rw [Nat.add_sub_cancel]
    exact turn_acts D L t ht u v z

end Slots
end CatLib.Frobenius.Disk
