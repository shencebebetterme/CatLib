/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionCoordinates

/-! # Transition frames for postcomposition on a functor category -/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [Preadditive C]

/-- The regular right action by postcomposition. -/
abbrev post (F : C ⥤ C) := (Functor.whiskeringRight C C C).obj F

abbrev lift {F G : C ⥤ C} (u : F ⟶ G) : post F ⟶ post G :=
  (Functor.whiskeringRight C C C).map u

theorem post_linear {k : Type*} [Field k] [Linear k C] (F : C ⥤ C) [F.Linear k] :
    (post F).Linear k where
  map_smul f r := Functor.whiskerRight_smul r f F

theorem sum_left {I : Type*} [Fintype I] (F : C ⥤ C) {G H : C ⥤ C} (u : I → (G ⟶ H)) :
    Functor.whiskerLeft F (∑ i, u i) = ∑ i, Functor.whiskerLeft F (u i) :=
  ((Functor.whiskeringLeft C C C).obj F).map_sum _ _

theorem sum_right {I : Type*} [Fintype I] {F G : C ⥤ C} (u : I → (F ⟶ G)) (H : C ⥤ C)
    [H.Additive] : Functor.whiskerRight (∑ i, u i) H = ∑ i, Functor.whiskerRight (u i) H :=
  (post H).map_sum _ _

namespace Frame

variable {I S T U : Type*} [DecidableEq I]
    {a : Transition I S} {b : Transition I T} {c : Transition I U}
    {N : I → C} {F G H : C ⥤ C}
    (P : Frame N F a) (Q : Frame N G b) (R : Frame N H c)

theorem inclusion_assoc [G.Additive] [H.Additive] (i j : I) (s : S) (t : T) (u : U) :
    ((P.mul Q).mul R).inclusion i j ((s,t),u) =
      (P.mul (Q.mul R)).inclusion i j (s,t,u) := by
  rw [inclusion_mul,inclusion_mul,inclusion_mul]
  simp only [mul,Transition.mul,Functor.map_comp,Functor.comp_map,assoc]

theorem inclusion_unit_left [F.Additive] (i j : I) (s : S) :
    ((trivial N).mul P).inclusion i j ((),s) = P.inclusion i j s := by
  rw [inclusion_mul]
  simp [trivial,Transition.trivial]

theorem inclusion_unit_right (i j : I) (s : S) :
    (P.mul (trivial N)).inclusion i j (s,()) = P.inclusion i j s := by
  unfold inclusion
  simp only [mul,Transition.mul,trivial,Transition.trivial,Functor.id_map,id_comp]

end Frame
end CatLib.Transition
