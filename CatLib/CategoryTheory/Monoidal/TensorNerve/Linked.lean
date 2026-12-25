/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:24:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.NestedCommutation
public import CatLib.CategoryTheory.Monoidal.TensorNerve.PowerAlgebra
public import CatLib.Algebra.Cosimplicial.Linking
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Linking bounds on the cosimplicial endomorphism algebra

Davydov §4. One change of block always gives separated intervals. For two
changes an additional possibility is a gap between two exterior blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open CatLib.Cosimplicial SimplexCategory Simplicial
variable {P Q T : SimplexCategory} {f : P ⟶ T} {g : Q ⟶ T}

theorem act_one {F : C ⥤ D} [F.Monoidal] (h : Linked 1 f g)
    (s : Cochains F (Fin (P.len+1))) (t : Cochains F (Fin (Q.len+1))) :
    Commute (act f.toOrderHom s) (act g.toOrderHom t) := by
  rcases linked_one_iff.mp h with e | e
  · exact act_commute e s t
  · exact (act_commute e t s).symm

theorem act_blocks (x : Blocks 2 f g)
    (s : Cochains (𝟭 C) (Fin (P.len+1))) (t : Cochains (𝟭 C) (Fin (Q.len+1))) :
    Commute (act f.toOrderHom s) (act g.toOrderHom t) := by
  have right (j) : x.right (g.toOrderHom j) = 1 := by
    have := x.right_le j
    have := x.right_odd j
    omega
  let p : Gap f.toOrderHom (g.toOrderHom.monotone (bot_le : (⊥ : Fin (Q.len+1)) ≤ ⊤)) := {
    before i := x.left (f.toOrderHom i) = 0
    initial := by
      intro i j e h
      have := x.left_mono e
      dsimp at *
      omega
    left i h := x.lr i ⊥ (by rw [h, right]; decide)
    right i h := x.rl i ⊤ (by
      have := x.left_even i
      rw [right]
      omega) }
  by_cases h : p.before ⊥
  · by_cases e : p.before ⊤
    · exact act_commute (p.left _ e) s t
    · exact act_gap_commute p h e s t
  · exact (act_commute (p.right _ h) t s).symm

theorem act_two (h : Linked 2 f g)
    (s : Cochains (𝟭 C) (Fin (P.len+1))) (t : Cochains (𝟭 C) (Fin (Q.len+1))) :
    Commute (act f.toOrderHom s) (act g.toOrderHom t) := by
  rcases h with h | h <;> obtain ⟨x⟩ := h
  · exact act_blocks x s t
  · exact (act_blocks x t s).symm

variable (F : C ⥤ D) [F.Monoidal] (R : Type*) [CommRing R]
section Linear
variable [Preadditive D] [Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D]

theorem one_commutative : CommutativeTo 1 (powerAlgebra F R) := by
  intro P T f g h s t
  obtain ⟨a,rfl⟩ := (endPower F P.len R).surjective s
  obtain ⟨b,rfl⟩ := (endPower F P.len R).surjective t
  rw [powerAlgebra_natural, powerAlgebra_natural]
  exact (act_one h a b).map (endPower F T.len R)

end Linear

theorem two_commutative (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C]
    [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] :
    CommutativeTo 2 (powerAlgebra (𝟭 C) R) := by
  intro P T f g h s t
  obtain ⟨a,rfl⟩ := (endPower (𝟭 C) P.len R).surjective s
  obtain ⟨b,rfl⟩ := (endPower (𝟭 C) P.len R).surjective t
  rw [powerAlgebra_natural, powerAlgebra_natural]
  exact (act_two h a b).map (endPower (𝟭 C) T.len R)

theorem group_one_commutative : GroupCommutativeTo 1 (powerGroup F) := by
  intro P T f g h s t
  obtain ⟨a,rfl⟩ := (autPower F P.len).surjective s
  obtain ⟨b,rfl⟩ := (autPower F P.len).surjective t
  rw [powerGroup_natural, powerGroup_natural]
  apply Commute.map _ (autPower F T.len)
  apply aut_toEnd_injective
  exact (act_one h a.toEnd b.toEnd).eq

theorem group_two_commutative (C : Type*) [Category* C] [MonoidalCategory C] :
    GroupCommutativeTo 2 (powerGroup (𝟭 C)) := by
  intro P T f g h s t
  obtain ⟨a,rfl⟩ := (autPower (𝟭 C) P.len).surjective s
  obtain ⟨b,rfl⟩ := (autPower (𝟭 C) P.len).surjective t
  rw [powerGroup_natural, powerGroup_natural]
  apply Commute.map _ (autPower (𝟭 C) T.len)
  apply aut_toEnd_injective
  exact (act_two h a.toEnd b.toEnd).eq

end CatLib.TensorNerve
