/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:05:43 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Coordinates
public import CatLib.CategoryTheory.Linear.TransitionComparison
public import CatLib.CategoryTheory.Linear.TransitionEvaluation
public import CatLib.FusionCategory.FusionChannels.ActionGenerators

/-! # Identifying the right actions of the two generators

The four regular words are a system of Schur generators. Matching the
two one-step frames extends the chosen word isomorphisms to natural
intertwiners. The three arrays of coordinates then prove all relations,
including separate equalities for the two copies of each large summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category ActionComparison Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {F : C ⥤ D} {A Y : C ⥤ C} {B V : D ⥤ D}
    {X : C} {Z : D}

namespace Diagram

/-- Extend the comparison to the four words by composing the two steps. -/
def wordIso (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F) :
    ∀ i, F ⋙ word B V i ≅ word A Y i ⋙ F
  | (false,false) => one F
  | (true,false) => p
  | (false,true) => q
  | (true,true) => ActionComparison.mul p q

variable [F.Additive]

private theorem silence_matches {a : Transition State Unit} {N : State → C ⥤ C}
    {M : State → D ⥤ D} {P : Transition.Frame N (post A) a} {Q : Transition.Frame M (post B) a}
    {w : ∀ i, (M i).obj Z ≅ F.obj ((N i).obj X)} {p : F ⋙ B ≅ A ⋙ F}
    (h : Frame.Matches w (P.evaluate X) (Q.evaluate Z) p) :
    Frame.Matches w ((silence P).evaluate X) ((silence Q).evaluate Z) p := by
  rintro i (_|s)
  · exact h i ()
  simp [TransportSquare.Commutes,Frame.evaluate,silence]

variable [A.Additive] [Y.Additive] [B.Additive] [V.Additive]
    {S : Diagram A Y} {T : Diagram B V}
    {w : ∀ i, (word B V i).obj Z ≅ F.obj ((word A Y i).obj X)}
    {p : F ⋙ B ≅ A ⋙ F} {q : F ⋙ V ≅ Y ⋙ F}

omit [A.Additive] [B.Additive] in
theorem normal_matches
    (a : Frame.Matches w (S.aFrame.evaluate X) (T.aFrame.evaluate Z) p)
    (y : Frame.Matches w (S.yFrame.evaluate X) (T.yFrame.evaluate Z) q) (i : State) :
    Frame.Matches w ((S.normal i).evaluate X) ((T.normal i).evaluate Z) (wordIso p q i) := by
  rcases i with ⟨_|_,_|_⟩
  · exact silence_matches (P := empty A Y) (Q := empty B V) (Frame.matches_trivial w)
  · exact y
  · exact silence_matches a
  exact fun j s => a.mul y j ((),s)


variable (S : Diagram A Y) (T : Diagram B V)

/-- Compatibility of the two intertwiners with all generators of the
morphism spaces needed for the tensor product test. -/
structure Relations (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F) : Prop where
  line : ∀ W, At (one F) (ActionComparison.mul p p) S.line.hom T.line.hom W
  pass : ∀ W, At (ActionComparison.mul p q) (ActionComparison.mul q p)
    S.pass.hom T.pass.hom W
  square : ∀ s W, At (wordIso p q (out s)) (ActionComparison.mul q q) (S.col s).i (T.col s).i W

attribute [local instance] post_linear

variable [Linear ℂ C] [Linear ℂ D] [F.Linear ℂ] [A.Linear ℂ] [Y.Linear ℂ]
    [B.Linear ℂ] [V.Linear ℂ]

theorem intertwiners {M : Matrices} (d : SchurGenerators ℂ State C)
    (hd : d.obj = fun i => (word A Y i).obj X)
    (w : ∀ i, (word B V i).obj Z ≅ F.obj ((word A Y i).obj X))
    (x : S.Realizes M) (y : T.Realizes M) :
    ∃ (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F), S.Relations T p q := by
  obtain ⟨p,a⟩ := Frame.exists_matches d hd w (S.aComplete.evaluate X) (T.aComplete.evaluate Z)
  obtain ⟨q,b⟩ := Frame.exists_matches d hd w (S.yComplete.evaluate X) (T.yComplete.evaluate Z)
  refine ⟨p,q,?_⟩
  constructor
  · apply At.of_generators d
    rw [hd]
    have ht : (empty B V).Complete := fun _ => by simp [empty,Frame.trivial]; rfl
    exact (Frame.matches_trivial w).at_of_represents (a.mul a) (ht.evaluate Z)
      (x.unit.evaluate X) (y.unit.evaluate Z)
  · apply At.of_generators d
    rw [hd]
    exact (a.mul b).at_of_represents (b.mul a)
      (Frame.Complete.mul _ _ (T.aComplete.evaluate Z) (T.yComplete.evaluate Z))
      (x.pass.evaluate X) (y.pass.evaluate Z)
  · intro s
    apply At.of_generators d
    rw [hd]
    exact (normal_matches a b (out s)).at_of_represents (b.mul b)
      ((T.normalComplete (out s)).evaluate Z)
      ((x.square s).evaluate X) ((y.square s).evaluate Z)

end Diagram
end CatLib.RankFour.TwoDTwo
