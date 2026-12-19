/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:11:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.InnerDescent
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
structure Intertwiner (m : D) where
  iso : ∀ X, S.obj X ⊗ m ≅ m ⊗ R.obj X
  natural : ∀ {X Y} (f : X ⟶ Y), S.map f ▷ m ≫ (iso Y).hom = (iso X).hom ≫ m ◁ R.map f
  tensor : ∀ X Y, μ S X Y ▷ m ≫ (iso (X ⊗ Y)).hom =
    (α_ _ _ _).hom ≫ S.obj X ◁ (iso Y).hom ≫ (α_ _ _ _).inv ≫
      (iso X).hom ▷ R.obj Y ≫ (α_ _ _ _).hom ≫ m ◁ μ R X Y

def intertwine (K : D ⥤ D) [K.Monoidal] {m : D} (i : S ≅ R ⋙ K) [i.hom.IsMonoidal]
    (s : Radford.Crossing (F := K) (G := 𝟭 D) (μIso K) (μIso (𝟭 D)) m) :
    Intertwiner S R m where
  iso X := whiskerRightIso (i.app X) m ≪≫ s.iso (R.obj X)
  natural {X Y} f := by
    change _ ≫ i.hom.app Y ▷ m ≫ _ = (i.hom.app X ▷ m ≫ _) ≫ _
    erw [← comp_whiskerRight_assoc,i.hom.naturality,comp_whiskerRight,Category.assoc,
      s.natural (R.map f),Category.assoc]
    rfl
  tensor X Y := by
    have h := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
    change _ = _ ≫ μ K (R.obj X) (R.obj Y) ≫ K.map (μ R X Y) at h
    change _ ≫ i.hom.app (X ⊗ Y) ▷ m ≫ _ = _
    erw [← comp_whiskerRight_assoc,h,comp_whiskerRight,comp_whiskerRight,
      Category.assoc,Category.assoc,s.natural (μ R X Y),← Category.assoc (μ K _ _ ▷ m),
      s.tensor]
    dsimp only [Iso.trans_hom,whiskerRightIso_hom,Iso.app_hom,Functor.id_map,Functor.id_obj]
    change _ ≫ (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ m ◁ 𝟙 _) ≫ _ = _
    rw [whiskerLeft_id,Category.comp_id,tensorHom_def',comp_whiskerRight]
    simp only [Category.assoc]
    erw [associator_naturality_left_assoc,← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc,associator_naturality_middle_assoc,whiskerLeft_comp,
      comp_whiskerRight]
    simp only [Category.assoc]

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
  choose U ev bij using fun X : N => exists_end k X
  obtain ⟨m,hm,⟨s⟩⟩ := exists_crossing (k := k) K w (adjunction U ev bij).2
  obtain ⟨i,hi⟩ := t
  exact ⟨m,hm,⟨intertwine Q P K i s⟩⟩

end

end CatLib.CentralEnd.Inner
