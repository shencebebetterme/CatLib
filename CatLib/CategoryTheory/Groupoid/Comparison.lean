/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:29:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Skeletal

/-! # Comparing groupoids component by component

A map on objects inducing a bijection on connected components lifts to an
equivalence whenever the corresponding vertex groups are isomorphic.
Only the source needs to be replaced by its skeleton.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Groupoid
variable {C D : Type*} [Category* C] [Category* D] [IsGroupoid C] [gD : IsGroupoid D]

section Skeletal
variable (s : Skeletal C) (F : C → D) (a : ∀ X, Aut X ≃* Aut (F X))

private def onArrows {X Y : C} (f : X ⟶ Y) : F X ⟶ F Y := by
  have h := s ⟨asIso f⟩
  subst Y
  exact (a X (.of (asIso f))).asIso.hom

private def onSkeleton : C ⥤ D where
  obj := F
  map := onArrows s F a
  map_id X := by
    change (a X (.of (asIso (𝟙 X)))).asIso.hom = _
    have h : Aut.of (asIso (𝟙 X)) = 1 := Aut.ext (Iso.ext rfl)
    rw [h, map_one]
    rfl
  map_comp {X Y Z} f g := by
    have h := s ⟨asIso f⟩
    subst Y
    have h := s ⟨asIso g⟩
    subst Z
    have e : Aut.of (asIso (f ≫ g)) = Aut.of (asIso g) * Aut.of (asIso f) :=
      Aut.ext (Iso.ext rfl)
    change (a X (.of (asIso (f ≫ g)))).asIso.hom = _
    rw [e, map_mul]
    rfl

include gD in
private theorem onSkeleton_equivalence
    (inj : ∀ X Y, Nonempty (F X ⟶ F Y) → X = Y)
    (surj : ∀ Y, ∃ X, Nonempty (F X ⟶ Y)) :
    (onSkeleton s F a).IsEquivalence where
  faithful := ⟨by
    intro X Y f g h
    have e := s ⟨asIso f⟩
    subst Y
    have eq := (a X).injective (show a X (.of (asIso f)) = a X (.of (asIso g)) from
      Aut.ext (Iso.ext h))
    exact congrArg (fun u : Aut X => u.asIso.hom) eq⟩
  full := ⟨by
    intro X Y f
    have e := inj X Y ⟨f⟩
    subst Y
    change F X ⟶ F X at f
    obtain ⟨g, hg⟩ := (a X).surjective (.of (asIso f))
    refine ⟨g.asIso.hom, ?_⟩
    change (a X (.of (asIso g.asIso.hom))).asIso.hom = f
    rw [show Aut.of (asIso g.asIso.hom) = g from Aut.ext (Iso.ext rfl), hg]
    rfl⟩
  essSurj := ⟨fun Y => by
    obtain ⟨X,⟨f⟩⟩ := surj Y
    have e : F X ≅ Y := asIso f
    exact ⟨X,⟨e⟩⟩⟩

omit gD in
private theorem onSkeleton_mapAut (X : C) (u : Aut X) :
    (onSkeleton s F a).mapAut X u = a X u := by
  apply Aut.ext
  apply Iso.ext
  change (a X (.of (asIso u.asIso.hom))).asIso.hom = _
  rw [show Aut.of (asIso u.asIso.hom) = u from Aut.ext (Iso.ext rfl)]

end Skeletal

/-- Lift a correspondence on components and isomorphisms of automorphism
groups to an equivalence. The object map agrees with the specified one
up to isomorphism. On automorphisms the functor realizes the given maps
at representative objects, conjugating by the chosen identifications. -/
theorem exists_equivalence_of_components (F : C → D)
    (comp : ∀ X Y, Nonempty (X ⟶ Y) ↔ Nonempty (F X ⟶ F Y))
    (surj : ∀ Y, ∃ X, Nonempty (F X ⟶ Y))
    (a : ∀ X, Aut X ≃* Aut (F X)) :
    ∃ E : C ≌ D, (∀ X, Nonempty (E.functor.obj X ⟶ F X)) ∧
      ∀ X, ∃ (Y : C) (e : X ≅ Y) (i : E.functor.obj X ≅ F Y), ∀ u : Aut X,
        Aut.autMulEquivOfIso i (E.functor.mapAut X u) = a Y (Aut.autMulEquivOfIso e u) := by
  let S := skeletonEquivalence C
  let := isGroupoid_of_reflects_iso S.functor
  let G (X : Skeleton C) := F (S.functor.obj X)
  let b (X : Skeleton C) :=
    (S.fullyFaithfulFunctor.autMulEquivOfFullyFaithful X).trans (a (S.functor.obj X))
  have lift (X : C) : Nonempty (G (S.inverse.obj X) ⟶ F X) :=
    (comp _ _).mp ⟨(S.counitIso.app X).hom⟩
  have h : (onSkeleton (skeleton_skeletal C) G b).IsEquivalence := by
    apply onSkeleton_equivalence
    · intro X Y h
      obtain ⟨f⟩ := (comp _ _).mpr h
      exact skeleton_skeletal C ⟨S.functor.preimageIso (asIso f)⟩
    · intro Y
      obtain ⟨X,⟨f⟩⟩ := surj Y
      exact ⟨S.inverse.obj X,⟨(lift X).some ≫ f⟩⟩
  let H := onSkeleton (skeleton_skeletal C) G b
  refine ⟨S.symm.trans H.asEquivalence, lift, fun X =>
    ⟨_, (S.counitIso.app X).symm, Iso.refl _, fun u => ?_⟩⟩
  have eq :
      S.fullyFaithfulFunctor.autMulEquivOfFullyFaithful _ (S.inverse.mapAut X u) =
        Aut.autMulEquivOfIso (S.counitIso.app X).symm u := by
    apply Aut.ext
    apply Iso.ext
    change (S.inverse ⋙ S.functor).map u.asIso.hom =
      (S.counitIso.app X).hom ≫ u.asIso.hom ≫ (S.counitIso.app X).inv
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr (S.counitIso.hom.naturality u.asIso.hom)
  change Aut.autMulEquivOfIso (Iso.refl _) (H.mapAut _ (S.inverse.mapAut X u)) = _
  rw [← eq, show H.mapAut _ (S.inverse.mapAut X u) = b _ (S.inverse.mapAut X u) from
    onSkeleton_mapAut _ _ _ _ _]
  apply Aut.ext
  apply Iso.ext
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

end CategoryTheory.Groupoid
