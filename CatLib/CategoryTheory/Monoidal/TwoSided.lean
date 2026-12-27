/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:01:17 +08:00
-/
module

public import CatLib.CategoryTheory.Groupoid.CompatibleFamily
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Natural identifications along sections

A family of equivalences acts on a functor from both sides. An objectwise
identification can be made natural once the two actions cancel on loops.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory
namespace Functor
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    (A : B ⥤ C ⥤ C) (J : C ⥤ D) (T : B ⥤ D ⥤ D)

/-- Act on a fixed functor by precomposition and postcomposition. -/
def twoSided : B ⥤ C ⥤ D where
  obj X := A.obj X ⋙ J ⋙ T.obj X
  map f := A.map f ◫ whiskerLeft J (T.map f)
  map_id X := by
    ext
    simp
  map_comp f g := by
    rw [A.map_comp, T.map_comp, whiskerLeft_comp, NatTrans.exchange]

variable [MonoidalCategory C] [MonoidalCategory D] [J.Monoidal]
    [∀ X, (A.obj X).Monoidal] [∀ X, (T.obj X).Monoidal]
    [∀ {X Y} (f : X ⟶ Y), (A.map f).IsMonoidal]
    [∀ {X Y} (f : X ⟶ Y), (T.map f).IsMonoidal]

set_option backward.isDefEq.respectTransparency false

/-- Naturality of the normalized identifications across a groupoid. -/
theorem exists_natural_twoSided [IsGroupoid B]
    (base : ∀ X, ∃ t : A.obj X ⋙ J ⋙ T.obj X ≅ J, t.hom.IsMonoidal)
    (loops : ∀ X (a : X ⟶ X), (twoSided A J T).map a = 𝟙 _) :
    ∃ t : ∀ X, A.obj X ⋙ J ⋙ T.obj X ≅ J, (∀ X, (t X).hom.IsMonoidal) ∧
      ∀ {X Y} (f : X ⟶ Y) Z,
        (T.map f).app (J.obj ((A.obj X).obj Z)) ≫
          (T.obj Y).map (J.map ((A.map f).app Z)) ≫ (t Y).hom.app Z =
        (t X).hom.app Z := by
  let H := twoSided A J T
  let P (X : B) := {t : A.obj X ⋙ J ⋙ T.obj X ≅ J // t.hom.IsMonoidal}
  let R {X Y} (p : P X) (q : P Y) (f : X ⟶ Y) := H.map f ≫ q.val.hom = p.val.hom
  obtain ⟨t, ht⟩ := Groupoid.exists_compatible_family P R (by
    intro X Y Z p q r f g a b
    unfold R at *
    rw [H.map_comp, Category.assoc, b, a]) (by
    intro X Y i q
    have h : q.val.hom.IsMonoidal := q.property
    refine ⟨⟨H.mapIso i ≪≫ q.val, ?_⟩, rfl, ?_⟩
    · exact inferInstanceAs (NatTrans.IsMonoidal
        ((A.map i.hom ◫ whiskerLeft J (T.map i.hom)) ≫ q.val.hom))
    · change H.map i.inv ≫ H.map i.hom ≫ q.val.hom = _
      rw [← Category.assoc, ← H.map_comp, i.inv_hom_id, H.map_id, Category.id_comp])
    (fun X => ⟨_, (base X).choose_spec⟩) (by
      intro X a
      unfold R
      rw [show H.map a = 𝟙 _ from loops X a, Category.id_comp])
  refine ⟨fun X => (t X).val, fun X => (t X).property, ?_⟩
  intro X Y f Z
  simpa only [H, twoSided, NatTrans.comp_app, NatTrans.hcomp_app, whiskerLeft_app,
    comp_map, Category.assoc] using NatTrans.congr_app (ht f) Z

end Functor
end CategoryTheory
