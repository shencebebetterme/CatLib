/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:11:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.InnerDescent
public import CatLib.TensorCategory.Distinguished.CrossingComparison
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Intertwiners of two realizations of a central functor -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Inner
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.Monoidal MonoidallyIsomorphic
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
    (S R : B ⥤ D) [S.Monoidal] [R.Monoidal]

/-- A tensor-compatible family comparing the actions through a fixed object. -/
abbrev Intertwiner (m : D) :=
  Radford.Crossing (F := S) (G := R) (μIso S) (μIso R) m

def intertwine (K : D ⥤ D) [K.Monoidal] {m : D} (i : S ≅ R ⋙ K) [i.hom.IsMonoidal]
    (s : Radford.Crossing (F := K) (G := 𝟭 D) (μIso K) (μIso (𝟭 D)) m) :
    Intertwiner S R m :=
  (s.whisker R).changeSource ⟨i, NatTrans.IsMonoidal.tensor (τ := i.hom)⟩

section
variable {V : Type*} [Category* V] [MonoidalCategory V]

theorem cancel_left (J : V ⥤ B) [J.Monoidal] [J.IsEquivalence]
    (w : MonoidallyIsomorphic (J ⋙ S) (J ⋙ R)) : MonoidallyIsomorphic S R := by
  let E := J.asEquivalence
  let : E.functor.Monoidal := (inferInstance : J.Monoidal)
  let := E.inverseMonoidal
  have h (F : B ⥤ D) [F.Monoidal] : MonoidallyIsomorphic (E.inverse ⋙ J ⋙ F) F := by
    have l : MonoidallyIsomorphic (𝟭 _ ⋙ F) F :=
      ⟨F.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal F.leftUnitor.hom)⟩
    exact (assoc _ _ _).symm.trans (((counit E).whiskerRight _).trans l)
  exact (h S).symm.trans ((w.whiskerLeft _).trans (h R))

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] {N : Type*} [Category* N]
    [FiniteTensorCategory k N] {V : Type*} [Category* V] [MonoidalCategory V]

/-- When two tensor equivalences give the same central action, an
invertible object intertwines them. -/
theorem of_square (J : V ⥤ Center N) [J.Monoidal] [J.IsEquivalence]
    (H : V ⥤ B) [H.Monoidal] (P Q : B ⥤ N)
    [P.Monoidal] [Q.Monoidal] [P.IsEquivalence] [Q.IsEquivalence]
    (c : MonoidallyIsomorphic (J ⋙ Center.forget N) (H ⋙ P))
    (d : MonoidallyIsomorphic (J ⋙ Center.forget N) (H ⋙ Q)) :
    ∃ m : N, IsTensorInvertible m ∧ Nonempty (Intertwiner Q P m) := by
  let E := P.asEquivalence
  let : E.functor.Monoidal := (inferInstance : P.Monoidal)
  let := E.inverseMonoidal
  let K := E.inverse ⋙ Q
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ Q) Q :=
    ⟨Q.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal Q.leftUnitor.hom)⟩
  have t : MonoidallyIsomorphic Q (P ⋙ K) :=
    l.symm.trans (((unit E).whiskerRight _).trans (assoc _ _ _))
  have a : MonoidallyIsomorphic (Center.forget N) (Center.forget N ⋙ K) :=
    cancel_left _ _ J (d.trans <| (t.whiskerLeft H).trans <| (assoc _ _ _).symm.trans <|
      (c.symm.whiskerRight K).trans (assoc _ _ _))
  obtain ⟨w,hw⟩ := a
  obtain ⟨m,hm,⟨s⟩⟩ := crossing_of_trivial_lift (k := k) K w
  obtain ⟨i,hi⟩ := t
  exact ⟨m,hm,⟨intertwine Q P K i s⟩⟩

end

end CatLib.CentralEnd.Inner
