/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:18:03 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Coordinates
public import CatLib.CategoryTheory.Monoidal.TensorRightCoordinates
public import CatLib.FusionCategory.Grothendieck.TableSplittings

/-! # The 2D2 splittings in the right regular action -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}


def carrier (A Y : C) : State → C
  | (false,false) => 𝟙_ C
  | (true,false) => A
  | (false,true) => Y
  | (true,true) => A ⊗ Y

def presentation (A Y : C) : ∀ i, word (tensorRight A) (tensorRight Y) i ≅
    tensorRight (carrier A Y i)
  | (false,false) => unit C
  | (true,false) => atom A
  | (false,true) => atom Y
  | (true,true) => prod (atom A) (atom Y)

/-- Actual object splittings, with no orthonormality or positivity. -/
structure Splitting (A Y : C) where
  line : 𝟙_ C ≅ A ⊗ A
  pass : A ⊗ Y ≅ Y ⊗ A
  col : ∀ t : Slot, Retract (carrier A Y (out t)) (Y ⊗ Y)
  orthogonal : ∀ s t, s ≠ t → (col s).i ≫ (col t).r = 0
  total : ∑ s, (col s).r ≫ (col s).i = 𝟙 _

namespace Splitting
variable (S : Splitting A Y)
local notation "U" => atom A
local notation "V" => atom Y
local notation "UU" => prod U U
local notation "UV" => prod U V
local notation "VV" => prod V V
local notation "N" => presentation A Y

def diagram : Diagram (tensorRight A) (tensorRight Y) where
  line := iso (unit C) UU S.line
  pass := iso UV (prod V U) S.pass
  col s := retract (N (out s)) VV (S.col s)
  orthogonal s t h := by
    simp only [retract,compose,S.orthogonal s t h,zero]
  total := by
    simp only [retract,compose,← sum_transport,S.total,identity]

theorem col_inc (s : Slot) : IsMap (N (out s)) VV (S.diagram.col s).i :=
  IsMap.basic _ _ _

theorem col_ret (s : Slot) : IsMap VV (N (out s)) (S.diagram.col s).r :=
  IsMap.basic _ _ _

theorem line_hom : IsMap (unit C) UU S.diagram.line.hom := IsMap.basic _ _ _
theorem line_inv : IsMap UU (unit C) S.diagram.line.inv := IsMap.basic _ _ _
theorem pass_hom : IsMap UV (prod V U) S.diagram.pass.hom := IsMap.basic _ _ _
theorem pass_inv : IsMap (prod V U) UV S.diagram.pass.inv := IsMap.basic _ _ _

theorem front_hom (i : State) :
    IsMap (N (!i.1,i.2)) (prod U (N i)) (S.diagram.front i).hom := by
  rcases i with ⟨_|_,_|_⟩
  · exact IsMap.unit_right_inv _
  · exact ⟨_,identity UV⟩
  · exact S.line_hom
  exact ((S.line_hom.right V).rebracket (IsMap.unit_left_inv V)).retarget (IsMap.assoc U U V)

theorem front_inv (i : State) :
    IsMap (prod U (N i)) (N (!i.1,i.2)) (S.diagram.front i).inv := by
  rcases i with ⟨_|_,_|_⟩
  · exact IsMap.unit_right _
  · exact ⟨_,identity UV⟩
  · exact S.line_inv
  exact ((S.line_inv.right V).rebracket (IsMap.assoc_inv U U V)).retarget (IsMap.unit_left V)

theorem empty_translated : Translated (Diagram.empty (tensorRight A) (tensorRight Y)) N (unit C) :=
  ⟨fun i _ => IsMap.unit_right_inv (N i),fun i _ => IsMap.unit_right (N i)⟩

theorem a_translated : Translated S.diagram.aFrame N U := by
  constructor
  · rintro ⟨_|_,_|_⟩ _
    · exact IsMap.unit_left_inv _
    · exact S.pass_hom
    · exact S.line_hom
    exact ((S.front_hom mixed).comp (S.pass_hom.left U)).retarget (IsMap.assoc_inv U V U)
  rintro ⟨_|_,_|_⟩ _
  · exact IsMap.unit_left _
  · exact S.pass_inv
  · exact S.line_inv
  exact ((S.pass_inv.left U).rebracket (IsMap.assoc U V U)).comp (S.front_inv mixed)

theorem y_translated : Translated S.diagram.yFrame N V := by
  constructor
  · rintro ⟨_|_,_|_⟩ t
    · cases t
      · exact IsMap.unit_left_inv _
      exact ⟨_,zero _ _⟩
    · exact S.col_inc _
    · cases t
      · exact ⟨_,identity UV⟩
      exact ⟨_,zero _ _⟩
    exact ((S.front_hom (out t)).comp ((S.col_inc t).left U)).retarget (IsMap.assoc_inv U V V)
  rintro ⟨_|_,_|_⟩ t
  · cases t
    · exact IsMap.unit_left _
    exact ⟨_,zero _ _⟩
  · exact S.col_ret _
  · cases t
    · exact ⟨_,identity UV⟩
    exact ⟨_,zero _ _⟩
  exact (((S.col_ret t).left U).rebracket (IsMap.assoc U V V)).comp (S.front_inv (out t))

theorem out_translated (s : Slot) :
    Translated (S.diagram.normal (out s)) N (N (out s)) := by
  rcases s with _|⟨_|_,v⟩
  · constructor
    · rintro i (_|t)
      · exact IsMap.unit_right_inv _
      exact ⟨_,zero _ _⟩
    rintro i (_|t)
    · exact IsMap.unit_right _
    exact ⟨_,zero _ _⟩
  · exact S.y_translated
  let h := S.a_translated.mul S.y_translated
  exact ⟨fun i t => h.inc i ((),t),fun i t => h.ret i ((),t)⟩

end Splitting
end CatLib.RankFour.TwoDTwo
