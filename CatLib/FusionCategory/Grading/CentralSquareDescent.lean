/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:55:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquareTransport
public import CatLib.CategoryTheory.Linear.GeneratorComparison
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Central comparisons detected on tensor generators

A tensor functor preserving the crossing on the generating objects
preserves it on finite sums. On the output side a fully faithful tensor
embedding reflects both the monoidal marking isomorphism and the
crossing equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreservesHalfBraiding
open TensorFunctor (factorComposite factorComposite_hom_app)
open CategoryTheory MonoidalCategory RelativeHalfBraiding TwoCategory.Gray Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

section
variable {B C D A : Type*} [Category* B] [Category* C] [Category* D] [Category* A]
    [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A]

/-- Existence of a monoidal marking comparison respecting the prescribed
half-braidings. -/
def Over (F : C ⥤ D) [F.Monoidal] (J : B ⥤ C) [J.Monoidal] (K : B ⥤ D) [K.Monoidal]
    (b : ∀ T, HalfBraiding (J.obj T)) (c : ∀ T, HalfBraiding (K.obj T)) : Prop :=
  ∃ i : J ⋙ F ≅ K, i.hom.IsMonoidal ∧ PreservesHalfBraiding F i b c

variable {J : B ⥤ C} [J.Monoidal] {K : B ⥤ D} [K.Monoidal] {L : B ⥤ A} [L.Monoidal]
    {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] {G : D ⥤ A} [G.Monoidal]
    {j : K ⋙ G ≅ L}
    {b : ∀ T, HalfBraiding (J.obj T)} {c : ∀ T, HalfBraiding (K.obj T)}
    {d : ∀ T, HalfBraiding (L.obj T)}

theorem Over.congr (a : F' ≅ F) [a.hom.IsMonoidal] (h : Over F J K b c) : Over F' J K b c := by
  obtain ⟨i,_,hi⟩ := h
  exact ⟨_,inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft J a.hom ≫ i.hom)),hi.congr a⟩

/-- Factor a monoidal comparison through a fully faithful output functor. -/
theorem exists_paste_right {j : K ⋙ G ≅ L} [G.Faithful] [G.Full] [j.hom.IsMonoidal]
    (e : J ⋙ F ⋙ G ≅ L) [e.hom.IsMonoidal] : ∃ i : J ⋙ F ≅ K, i.hom.IsMonoidal ∧ factorComposite i j = e := by
  let w := Functor.associator J F G ≪≫ e ≪≫ j.symm
  let : w.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator J F G).hom ≫ e.hom ≫ j.inv))
  obtain ⟨i,⟨hi,hw⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight G w
  have eq : factorComposite i j = e := by
    apply Iso.ext
    change (Functor.associator J F G).inv ≫ Functor.whiskerRight i.hom G ≫ j.hom = _
    rw [hw]
    simp [w]
  exact ⟨i,hi,eq⟩

/-- Factor out the first marking isomorphism of a composite. -/
theorem exists_paste_left {i : J ⋙ F ≅ K} [i.hom.IsMonoidal]
    (e : J ⋙ F ⋙ G ≅ L) [e.hom.IsMonoidal] : ∃ j : K ⋙ G ≅ L, j.hom.IsMonoidal ∧ factorComposite i j = e := by
  let j := Functor.isoWhiskerRight i.symm G ≪≫ Functor.associator J F G ≪≫ e
  have eq : factorComposite i j = e := by
    ext T
    simp only [factorComposite_hom_app,j,Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app,Iso.symm_hom,← G.map_comp_assoc,Iso.hom_inv_id_app,
      G.map_id,Category.id_comp]
    simp
  exact ⟨j,inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight i.inv G ≫
    (Functor.associator J F G).hom ≫ e.hom)),eq⟩

theorem Over.comp_right_iff [G.Faithful] [G.Full] [j.hom.IsMonoidal]
    (q : PreservesHalfBraiding G j c d) : Over (F ⋙ G) J L b d ↔ Over F J K b c := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,hi,eq⟩ := exists_paste_right (j := j) e
    rw [← eq] at h
    exact ⟨i,hi,h.of_comp_right q⟩
  · rintro ⟨i,_,h⟩
    exact ⟨factorComposite i j,inferInstance,h.trans q⟩

end

variable {B A : Type*} [Category* B] [Category* A] [Preadditive A]
    [MonoidalCategory A] [MonoidalPreadditive A]
    {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [HasFiniteBiproducts D]
    {J : B ⥤ C} {K : B ⥤ D} {L : B ⥤ A}
    {G : D ⥤ A} [G.Monoidal] [G.Additive] (R : TensorGenerators k C D)
    {i : J ⋙ R.functor ≅ K} {j : K ⋙ G ≅ L}
    {b : ∀ T, HalfBraiding (J.obj T)} {c : ∀ T, HalfBraiding (K.obj T)}
    {d : ∀ T, HalfBraiding (L.obj T)}

theorem of_comp_left (h : PreservesHalfBraiding (R.functor ⋙ G) (factorComposite i j) b d)
    (q : PreservesHalfBraiding R.functor i b c) : PreservesHalfBraiding G j c d := by
  apply of_square
  intro T y
  rw [Square,tensorHom_id,id_tensorHom]
  apply R.map_ext (G ⋙ tensorLeft (G.obj (K.obj T)))
  intro x f
  have s := h.comp_left_app q T x
  rw [Square,tensorHom_id,id_tensorHom] at s
  have n : G.obj (K.obj T) ◁ G.map f ≫ (mapCrossing G ((c T).β y)).hom =
      (mapCrossing G ((c T).β (R.functor.obj x))).hom ≫ G.map f ▷ G.obj (K.obj T) :=
    (ofTensorFunctor G ⟨K.obj T,c T⟩).naturality f
  change G.obj (K.obj T) ◁ G.map f ≫ _ = G.obj (K.obj T) ◁ G.map f ≫ _
  rw [whisker_exchange_assoc,(d T).naturality,← Category.assoc,s,Category.assoc,
    whisker_exchange,← Category.assoc,← n,Category.assoc]

theorem Over.comp_left_iff [MonoidalCategory B] [J.Monoidal] [K.Monoidal] [L.Monoidal]
    [i.hom.IsMonoidal] (q : PreservesHalfBraiding R.functor i b c) :
    Over (R.functor ⋙ G) J L b d ↔ Over G K L c d := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨j,hj,eq⟩ := exists_paste_left (i := i) e
    rw [← eq] at h
    exact ⟨j,hj,of_comp_left R h q⟩
  · rintro ⟨j,_,h⟩
    exact ⟨factorComposite i j,inferInstance,q.trans h⟩

end CatLib.PreservesHalfBraiding
