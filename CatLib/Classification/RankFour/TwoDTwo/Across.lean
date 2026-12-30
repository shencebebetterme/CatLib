/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:50 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.CrossingSupport

/-! # Passing the generator across the two normal forms

The line normalization says that passing across two adjacent copies
of the line agrees with removing them. Consequently the extra line
in the normal form `AY` introduces no additional coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] (D : Diagram A Y)

def mover : ∀ g : Bool, word A Y (g,true) ⋙ Y ⟶ Y ⋙ word A Y (g,true)
  | false => 𝟙 _
  | true => D.pass.hom ▷ₜ Y

omit [A.Additive] in
theorem after_left {S : Type} {a : Transition State S} {F : C ⥤ C} [F.Additive]
    (P : Frame (word A Y) (post F) a) (g : Bool) (j : State) (r : Slot) (l : S) :
    (D.leftY.mul P).inclusion (g,true) j (r,l) =
      (D.yFrame.mul P).inclusion (g,true) j (r,l) ≫ D.mover g ▷ₜ F := by
  rw [Frame.inclusion_mul,Frame.inclusion_mul]
  cases g
  · erw [show D.mover false ▷ₜ F = 𝟙 _ from (post F).map_id _,comp_id]
    rfl
  rw [show D.leftY.inc (true,true) r = D.yFrame.inc (true,true) r ≫ D.mover true from rfl,
    (post F).map_comp,assoc]
  rfl

omit [A.Additive] in
theorem prefix_line (h : D.Balanced) (j : State) (k : State) (t : Slot) :
    D.leftY.inclusion (shift true j) k t ≫ Y ◁ₜ (D.front j).hom =
      (D.normal j).inclusion mixed k t ≫ D.pass.hom ▷ₜ word A Y j := by
  rcases j with ⟨_|_,_|_⟩
  · cases t
    · change D.leftY.inclusion lineState k none ≫ 𝟙 _ =
        (D.normal base).inclusion mixed k none ≫ D.pass.hom ▷ₜ word A Y base
      by_cases d : k = mixed
      · subst k
        rw [show D.leftY.inclusion lineState mixed none = D.pass.hom from
            Frame.inclusion_self _ _ _, show (D.normal base).inclusion mixed mixed none = 𝟙 _
            from Frame.inclusion_self _ _ _,comp_id,id_comp]
        rfl
      rw [D.leftY.inclusion_zero _ _ _ d,(D.normal base).inclusion_zero mixed k none d,
        Limits.zero_comp,Limits.zero_comp]
    rename_i v
    rw [D.leftY.absent_inclusion (shift true (false,false)) k (some v) rfl,
      (D.normal (false,false)).absent_inclusion mixed k (some v) rfl,Limits.zero_comp,Limits.zero_comp]
  · change D.leftY.inclusion mixed k t ≫ 𝟙 _ = D.yFrame.inclusion mixed k t ≫ D.pass.hom ▷ₜ Y
    rw [comp_id]
    by_cases d : k = leftStep.target mixed t
    · subst k
      rw [Frame.inclusion_self, show D.yFrame.inclusion mixed (leftStep.target mixed t) t =
        D.yFrame.inc mixed t from Frame.inclusion_self _ _ _]
      rfl
    rw [D.leftY.inclusion_zero _ _ _ d,D.yFrame.inclusion_zero _ _ _ d,Limits.zero_comp]
  · cases t
    · by_cases d : k = generator
      · subst k
        change D.leftY.inclusion base generator none ≫ Y ◁ₜ D.line.hom =
          (D.normal lineState).inclusion mixed generator none ≫ D.pass.hom ▷ₜ A
        rw [show D.leftY.inclusion base generator none = 𝟙 _ from Frame.inclusion_self _ _ _,
          show (D.normal lineState).inclusion mixed generator none = (D.suffixA mixed).hom
            from Frame.inclusion_self _ _ _,id_comp]
        exact h.trans (assoc _ _ _).symm
      rw [D.leftY.inclusion_zero _ _ _ d,(D.normal _).inclusion_zero _ _ _ d,
        Limits.zero_comp,Limits.zero_comp]
    rename_i v
    rw [D.leftY.absent_inclusion (shift true (true,false)) k (some v) rfl,
      (D.normal (true,false)).absent_inclusion mixed k (some v) rfl,Limits.zero_comp,Limits.zero_comp]
  change D.yFrame.inclusion generator k t ≫ (Y ◁ₜ D.line.hom) ▷ₜ Y =
    (D.normal mixed).inclusion mixed k t ≫ D.pass.hom ▷ₜ (A ⋙ Y)
  have e : (D.normal mixed).inclusion mixed k t =
      D.yFrame.inclusion generator k t ≫ (D.suffixA mixed).hom ▷ₜ Y := by
    change D.ay.inclusion mixed k ((),t) = _
    exact Frame.inclusion_mul _ _ _ _ _ _
  rw [e,assoc,show Y ◁ₜ D.line.hom =
    (D.suffixA mixed).hom ≫ D.pass.hom ▷ₜ A from h.trans (assoc _ _ _).symm]
  exact congrArg (_ ≫ ·) ((post Y).map_comp _ _)

omit [A.Additive] in
theorem wrapped (h : D.Balanced) {F : C ⥤ C} (j : State)
    (f : word A Y j ⟶ Y ⋙ F) (k : State) (t : Slot) :
    D.leftY.inclusion (shift true j) k t ≫ Y ◁ₜ ((D.front j).hom ≫ A ◁ₜ f) =
      ((D.normal j).inclusion mixed k t ≫ (A ⋙ Y) ◁ₜ f) ≫ D.mover true ▷ₜ F := by
  rw [Functor.whiskerLeft_comp,← assoc,D.prefix_line h,assoc,assoc]
  congr 1
  ext T
  exact f.naturality (D.pass.hom.app T)

omit [A.Additive] in
theorem plain {F : C ⥤ C} (j : State)
    (f : word A Y j ⟶ Y ⋙ F) (k : State) (t : Slot) :
    D.leftY.inclusion j k t ≫ Y ◁ₜ f =
      ((D.normal j).inclusion generator k t ≫ Y ◁ₜ f) ≫ D.mover false ▷ₜ F := by
  erw [show D.mover false ▷ₜ F = 𝟙 _ from (post F).map_id _,comp_id]
  rfl

end Diagram
end CatLib.RankFour.TwoDTwo
