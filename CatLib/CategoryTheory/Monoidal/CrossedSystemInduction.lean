/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:42:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemImage
public import CatLib.CategoryTheory.Monoidal.FactorFunctorEvaluation
public import CatLib.CategoryTheory.Monoidal.CrossedSystemCategory

/-! # A linear tensor functor on pairs from images of the generators -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.Image
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {k G C D : Type*} [Field k] [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [MonoidalLinear k C] [MonoidalLinear k D] {S : LinearData k G C}
  {J : C ⥤ D} [J.Monoidal] [J.Additive] [J.Linear k]
  (P : S.data.Image J) {g h m : G}
set_option backward.isDefEq.respectTransparency false

abbrev slice (g : G) := J ⋙ tensorRight (P.line g)
def assembly : S.Part ⥤ D :=
  OrthogonalSum.fold (D := fun _ : G => C) P.slice

instance assemblyAdditive : P.assembly.Additive :=
  inferInstanceAs (OrthogonalSum.fold (D := fun _ : G => C) P.slice).Additive
instance assemblyLinear : P.assembly.Linear k :=
  inferInstanceAs ((OrthogonalSum.fold (D := fun _ : G => C) P.slice).Linear k)

def comparison (X Y : S.Part) :
    P.assembly.obj (X ⊗ Y) ≅ P.assembly.obj X ⊗ P.assembly.obj Y :=
  let x : S.Pairs := X
  let y : S.Pairs := Y
  P.evalIso (g := x.degree) (h := y.degree) rfl x.obj y.obj

omit [Linear k D] [MonoidalLinear k D] [Functor.Linear k J]

theorem comparison_natural {X Y Z W : S.Part} (f : X ⟶ Y) (r : Z ⟶ W) :
    P.assembly.map (f ⊗ₘ r) ≫ (P.comparison Y W).hom =
      (P.comparison X Z).hom ≫ (P.assembly.map f ⊗ₘ P.assembly.map r) := by
  obtain ⟨g,A⟩ := X
  obtain ⟨j,B⟩ := Y
  obtain ⟨h,U⟩ := Z
  obtain ⟨l,V⟩ := W
  by_cases a : g = j
  case neg =>
    rw [show f = 0 from OrthogonalSum.orthogonal f a]
    simp [MonoidalCategory.tensorHom_def]
  by_cases b : h = l
  case neg =>
    rw [show r = 0 from OrthogonalSum.orthogonal r b]
    simp [MonoidalCategory.tensorHom_def]
  subst j l
  obtain ⟨x,rfl⟩ := (S.tag g).map_surjective (X := A) (Y := B) f
  obtain ⟨y,rfl⟩ := (S.tag h).map_surjective (X := U) (Y := V) r
  let F := OrthogonalSum.fold (D := fun _ : G => C) P.slice
  change F.map (S.products.map ((S.tag g).map x) ((S.tag h).map y)) ≫ _ =
    _ ≫ (F.map ((S.tag g).map x) ⊗ₘ F.map ((S.tag h).map y))
  rw [S.products_map]
  simp only [F,CrossedSystem.LinearData.tag,OrthogonalSum.fold_map]
  exact FactorImage.join_natural J (P.prodAt rfl) _ _ x y _ (P.natural g y)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem assembly_transport {A X Y : C} (p : g*h = m)
    (f : A ≅ S.data.mul g h X Y) :
    P.assembly.map (S.tagIso p.symm f).hom ≫
        (P.evalIso (g := g) (h := h) rfl X Y).hom =
      J.map f.hom ▷ P.line m ≫ (P.evalIso p X Y).hom := by
  subst m
  change (OrthogonalSum.fold (D := fun _ : G => C) P.slice).map
    ((S.tag _).map f.hom) ≫ _ = _
  simp only [CrossedSystem.LinearData.tag,OrthogonalSum.fold_map]
  rfl

theorem comparison_assoc (X Y Z : S.Part) :
    P.assembly.map (α_ X Y Z).inv ≫ (P.comparison (X ⊗ Y) Z).hom ≫
        (P.comparison X Y).hom ▷ P.assembly.obj Z =
      (P.comparison X (Y ⊗ Z)).hom ≫ P.assembly.obj X ◁ (P.comparison Y Z).hom ≫
        (α_ _ _ _).inv := by
  have e : P.assembly.map (α_ X Y Z).inv = P.assembly.map (S.app X Y Z).hom :=
    congrArg Iso.inv (show P.assembly.mapIso (α_ X Y Z) =
      P.assembly.mapIso (S.app X Y Z).symm from Iso.ext rfl)
  rw [e,← assoc]
  obtain ⟨g,A⟩ := X
  obtain ⟨h,B⟩ := Y
  obtain ⟨l,U⟩ := Z
  have t := P.assembly_transport (mul_assoc g h l)
    (S.data.reassociate l (g := g) (h := h) rfl rfl A B U)
  refine Eq.trans (congrArg (· ≫ _) t) ?_
  rw [assoc,← assoc (P.comparison _ _).hom]
  have a := FactorImage.subst_left J (P.evalIso (g := g) (h := h) rfl A B)
    (P.prodAt (mul_assoc g h l)) (P.cross (g*h) U)
  have b := FactorImage.subst_right J A (P.evalIso (g := h) (h := l) rfl B U)
    (P.prodAt (rfl : g*(h*l) = g*(h*l))) (P.cross g (S.data.mul h l B U))
  exact (congrArg (_ ≫ ·) a).trans ((P.reassociate_eval l rfl rfl (mul_assoc g h l) rfl
    A B U).symm.trans (congrArg (· ≫ _) b.symm))

theorem unit_invertible : IsTensorInvertible (P.assembly.obj (𝟙_ S.Part)) :=
  (S.unit_invertible.map J).tensor (P.inv 1)

def assemblyUnit : 𝟙_ D ≅ P.assembly.obj (𝟙_ S.Part) := by
  let U := 𝟙_ S.Part
  let := P.unit_invertible.isEquivalence_tensorRight
  exact (tensorRight (P.assembly.obj U)).preimageIso
    (λ_ _ ≪≫ P.assembly.mapIso (λ_ U).symm ≪≫ P.comparison U U)

instance : P.assembly.Monoidal :=
  (coreMonoidalOfAssociativity P.assembly P.assemblyUnit (fun X Y => (P.comparison X Y).symm)
    (by
      intro X Y Z W f r
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
      exact (P.comparison_natural f r).symm)
    (by
      intro X Y Z
      have h : P.assembly.mapIso (α_ X Y Z).symm ≪≫ P.comparison (X ⊗ Y) Z ≪≫
          whiskerRightIso (P.comparison X Y) (P.assembly.obj Z) =
          P.comparison X (Y ⊗ Z) ≪≫ whiskerLeftIso (P.assembly.obj X) (P.comparison Y Z) ≪≫
            (α_ _ _ _).symm := Iso.ext (P.comparison_assoc X Y Z)
      simpa only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv, assoc] using congrArg Iso.inv h)).toMonoidal

end CatLib.CrossedSystem.Image
