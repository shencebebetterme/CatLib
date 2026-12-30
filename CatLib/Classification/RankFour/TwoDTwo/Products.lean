/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:07:53 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Comparison
public import CatLib.Classification.RankFour.TwoDTwo.Splitting
public import CatLib.Classification.RankFour.FourWords
public import CatLib.CategoryTheory.Monoidal.TensorRightLink

/-! # Lifting maps into products of the four 2D2 words -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory MonoidalCategory FourWords TensorRightComparison
open TensorLink
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {F : C ⥤ D} {A Y : C} {B V : D}
    {p : F ⋙ tensorRight B ≅ tensorRight A ⋙ F}
    {q : F ⋙ tensorRight V ≅ tensorRight Y ⋙ F}

/-- The link for a normal word uses its actual parenthesization. -/
def wordLink (p : F ⋙ tensorRight B ≅ tensorRight A ⋙ F)
    (q : F ⋙ tensorRight V ≅ tensorRight Y ⋙ F) (i : State) :
    TensorLink F (carrier A Y i) (carrier B V i) :=
  link (presentation A Y i) (presentation B V i) (Diagram.wordIso p q i)

variable {S : Splitting A Y} {T : Splitting B V}

local notation "P" => TensorLink.ofNatIso p
local notation "Q" => TensorLink.ofNatIso q
local notation "L" => links P Q

theorem spanned_word [F.Additive] [F.Linear ℂ] (d : SchurGenerators ℂ (Fin 4) C) (hd : d.obj = normalWords A Y)
    (i : State) : Spanned L (wordLink p q i) := by
  have base := Spanned.generator d hd L
  rcases i with ⟨_|_,_|_⟩ <;>
    simp only [wordLink,presentation,Diagram.wordIso,link_unit,link_prod]
  · exact base 0
  · change Spanned L (link (atom Y) (atom V) q)
    rw [link_atom]
    exact base 3
  · change Spanned L (link (atom A) (atom B) p)
    rw [link_atom]
    exact base 1
  · exact base 2

namespace Splitting
variable (h : S.diagram.Relations T.diagram p q)
include h

theorem line_pair :
    (TensorLink.unit F).Pairs ((P).mul P) S.line.hom T.line.hom := by
  have m := pairs (TensorRightComparison.unit C) (TensorRightComparison.unit D) (prod (atom A) (atom A)) (prod (atom B) (atom B))
    (ActionComparison.one F) (ActionComparison.mul p p) S.line.hom T.line.hom h.line
  rw [link_unit,link_prod] at m
  exact m

theorem pass_pair :
    ((P).mul Q).Pairs ((Q).mul P) S.pass.hom T.pass.hom := by
  have m := pairs (prod (atom A) (atom Y)) (prod (atom B) (atom V))
    (prod (atom Y) (atom A)) (prod (atom V) (atom B))
    (ActionComparison.mul p q) (ActionComparison.mul q p) S.pass.hom T.pass.hom h.pass
  rw [link_prod,link_prod] at m
  exact m

theorem square_pair (s : Slot) :
    (wordLink p q (out s)).Pairs ((Q).mul Q) (S.col s).i (T.col s).i := by
  have m := pairs (presentation A Y (out s)) (presentation B V (out s))
    (prod (atom Y) (atom Y)) (prod (atom V) (atom V))
    (Diagram.wordIso p q (out s)) (ActionComparison.mul q q)
    (S.col s).i (T.col s).i (h.square s)
  rw [link_prod] at m
  exact m

theorem products [F.Additive] [F.Linear ℂ] (d : SchurGenerators ℂ (Fin 4) C) (hd : d.obj = normalWords A Y)
    (i j : Fin 4) : Spanned L ((L i).mul (L j)) := by
  have base := Spanned.generator d hd L
  have u : Spanned L (TensorLink.unit F) := base 0
  have y : Spanned L Q := base 3
  have aa := u.iso (line_pair h)
  have aay : Spanned L (((P).mul P).mul Q) :=
    (y.of_iso (Q).left_pair).iso (e := S.line ▷ᵢ Y) (e' := T.line ▷ᵢ V) ((line_pair h).right Q)
  have yy : Spanned L ((Q).mul Q) :=
    Spanned.of_splitting (fun s => wordLink p q (out s)) (fun _ => spanned_word d hd _)
      (i := fun s => (S.col s).i) (r := fun s => (S.col s).r)
      (fun s => ⟨_,square_pair h s⟩) S.total
  exact FourWords.products d hd (pass_pair h) aa aay yy i j

end Splitting
end CatLib.RankFour.TwoDTwo
