/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:17:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionInterchange
public import CatLib.CategoryTheory.Linear.TransitionSupport
public import CatLib.CategoryTheory.Monoidal.TensorRightMaps

/-! # Coordinates on the right regular action

A right action preserves the image of morphisms on tensor factors.
Thus Schur's lemma on the original factors gives matrices for the
induced transformations in the regular action, even though those
endofunctors need not be simple in the functor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory Category MonoidalCategory Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I S T : Type*} {a : Transition I S} {b : Transition I T}
    {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    {N : I → C ⥤ C} {X : I → C} {F G : C ⥤ C} {Y Z : C}
    {U : ∀ i, N i ≅ tensorRight (X i)} {v : F ≅ tensorRight Y} {w : G ≅ tensorRight Z}
    {P : Frame N (post F) a} {Q : Frame N (post G) b}

/-- All slots are transported from the monoidal category. -/
structure Translated (P : Frame N (post F) a) (U : ∀ i, N i ≅ tensorRight (X i))
    (v : F ≅ tensorRight Y) : Prop where
  inc : ∀ i s, IsMap (U (a.target i s)) (prod (U i) v) (P.inc i s)
  ret : ∀ i s, IsMap (prod (U i) v) (U (a.target i s)) (P.ret i s)

theorem Translated.mul [G.Additive] (p : Translated P U v) (q : Translated Q U w) :
    Translated (P.join Q) U (prod v w) := by
  constructor
  · rintro i ⟨s,t⟩
    exact ((q.inc _ t).comp ((p.inc i s).right w)).retarget (IsMap.assoc _ _ _)
  rintro i ⟨s,t⟩
  exact (((p.ret i s).right w).comp (q.ret _ t)).rebracket (IsMap.assoc_inv _ _ _)

variable {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Transport preserves finite sums of maps. -/
theorem sum_transport {J : Type*} [Fintype J] (v : F ≅ tensorRight Y)
    (w : G ≅ tensorRight Z) (f : J → (Y ⟶ Z)) :
    transport v w (∑ j, f j) = ∑ j, transport v w (f j) := by
  simp only [transport,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]

private theorem transport_scalar [DecidableEq I] {i j : I} (f : X i ⟶ X j)
    (h : Frame.Scalar k X f) (U : ∀ i, N i ≅ tensorRight (X i)) :
    Frame.Scalar k N (transport (U i) (U j) f) := by
  unfold Frame.Scalar at *
  split at h
  · rename_i e
    subst j
    obtain ⟨z,rfl⟩ := h
    rw [dite_eq_left rfl]
    exact ⟨z,by simp [smul]⟩
  rename_i n
  rw [dite_eq_right n,h,zero]

theorem Translated.entries [DecidableEq I] [Fintype T]
    (p : Translated P U v) (q : Translated Q U w) (d : Q.Complete)
    (schur : ∀ (i j : I) (f : X i ⟶ X j), Frame.Scalar k X f)
    {f₀ : F ⟶ G} (h : IsMap v w f₀) :
    ∃ m : Entries k I S T, Supported a b m ∧ P.Represents Q (lift f₀) m := by
  apply Frame.exists_entries _ _ _ d
  intro i s t _ _
  obtain ⟨f,hf⟩ := (p.inc i s).comp (((h.left (U i)).comp (q.ret i t)))
  rw [← show transport (U _) (U _) f = P.inc i s ≫ (lift f₀).app (N i) ≫ Q.ret i t from hf]
  exact transport_scalar _ (schur _ _ _) U

end CatLib.TensorRightComparison
