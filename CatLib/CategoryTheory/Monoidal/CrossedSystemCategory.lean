/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:26:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemUnit
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # The category of pairs and its neutral component -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 800000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.isDefEq.respectTransparency false

/-- The type carries the particular tensor product of S. -/
def Part := S.Pairs

instance : Category S.Part := inferInstanceAs (Category S.Pairs)
instance : Preadditive S.Part := inferInstanceAs (Preadditive S.Pairs)
instance : Linear k S.Part := inferInstanceAs (Linear k S.Pairs)
instance : MonoidalCategory S.Part := S.monoidal

instance : MonoidalPreadditive S.Part where
  whiskerLeft_zero {X Y Z} := map_zero (S.products.map (𝟙 X))
  zero_whiskerRight {X Y Z} := by
    change S.products.map (0 : Y ⟶ Z) (𝟙 X) = _
    rw [map_zero]
    rfl
  whiskerLeft_add {X Y Z} f g := map_add (S.products.map (𝟙 X)) f g
  add_whiskerRight {X Y Z} f g := by
    change S.products.map (f + g) (𝟙 X) = _
    rw [map_add]
    rfl

instance : MonoidalLinear k S.Part where
  whiskerLeft_smul X {_ _} r f := map_smul (S.products.map (𝟙 X)) r f
  smul_whiskerRight r {_ _} f X := by
    change S.products.map (r • f) (𝟙 X) = _
    rw [map_smul]
    rfl

def degree (X : S.Part) := (show S.Pairs from X).degree

def piece (g : G) : ObjectProperty S.Part := fun X => S.degree X = g

instance : (S.piece 1).IsMonoidal where
  prop_unit := rfl
  prop_tensor X Y hx hy := by
    change S.degree X * S.degree Y = 1
    rw [show S.degree X = 1 from hx,show S.degree Y = 1 from hy,one_mul]

def embedPiece (g : G) : D ⥤ (S.piece g).FullSubcategory :=
  OrthogonalSum.intoFiber (fun _ : G => D) g

instance (g : G) : (S.embedPiece g).IsEquivalence :=
  inferInstanceAs (OrthogonalSum.intoFiber (fun _ : G => D) g).IsEquivalence
instance (g : G) : (S.embedPiece g).Additive :=
  inferInstanceAs (OrthogonalSum.intoFiber (fun _ : G => D) g).Additive
instance (g : G) : (S.embedPiece g).Linear k :=
  inferInstanceAs ((OrthogonalSum.intoFiber (fun _ : G => D) g).Linear k)

abbrev Neutral := (S.piece 1).FullSubcategory
abbrev read : S.Pairs ⥤ D :=
  OrthogonalSum.fold (D := fun _ : G => D) (fun g => S.data.R 1 g)

def neutral : S.Neutral ⥤ D := (S.piece 1).ι ⋙ S.read

instance : S.neutral.IsEquivalence where
  faithful := by
    let := (inferInstance : S.read.Faithful)
    exact inferInstanceAs ((S.piece 1).ι ⋙ S.read).Faithful
  full := ⟨by
    rintro ⟨⟨g,X⟩,h⟩ ⟨⟨i,Y⟩,j⟩ f
    change g = 1 at h
    change i = 1 at j
    subst g i
    let r := (S.data.R 1 1).preimage (X := X) (Y := Y) f
    refine ⟨(S.embedPiece 1).map r,?_⟩
    exact (OrthogonalSum.fold_map (D := fun _ : G => D) (fun g => S.data.R 1 g)
      (i := 1) r).trans ((S.data.R 1 1).map_preimage f)⟩
  essSurj := ⟨fun X => ⟨(S.embedPiece 1).obj ((S.data.R 1 1).objPreimage X),
    ⟨(S.data.R 1 1).objObjPreimageIso X⟩⟩⟩

instance : S.neutral.Additive where
  map_add {X Y} {f g} := S.read.map_add (X := X.obj) (Y := Y.obj) (f := f.hom) (g := g.hom)
instance : S.neutral.Linear k where
  map_smul {X Y} f r := S.read.map_smul (X := X.obj) (Y := Y.obj) r f.hom

def δ (X Y : S.Neutral) :
    S.neutral.obj (X ⊗ Y) ≅ S.neutral.obj X ⊗ S.neutral.obj Y :=
  let x : S.Pairs := X.obj
  let y : S.Pairs := Y.obj
  S.data.move y.degree (g := 1) (h := x.degree) (m := 1)
    ((one_mul _).trans X.property) rfl x.obj y.obj

theorem δ_natural {X Y Z W : S.Neutral} (f : X ⟶ Y) (r : Z ⟶ W) :
    S.neutral.map (f ⊗ₘ r) ≫ (S.δ Y W).hom =
      (S.δ X Z).hom ≫ (S.neutral.map f ⊗ₘ S.neutral.map r) := by
  obtain ⟨⟨g,A⟩,p⟩ := X
  obtain ⟨⟨h,B⟩,q⟩ := Y
  obtain ⟨⟨i,C⟩,u⟩ := Z
  obtain ⟨⟨j,E⟩,v⟩ := W
  change g = 1 at p
  change h = 1 at q
  change i = 1 at u
  change j = 1 at v
  subst g h i j
  obtain ⟨x,rfl⟩ := (S.embedPiece 1).map_surjective (X := A) (Y := B) f
  obtain ⟨y,rfl⟩ := (S.embedPiece 1).map_surjective (X := C) (Y := E) r
  change S.read.map (S.products.map ((S.tag 1).map x) ((S.tag 1).map y)) ≫ _ =
    _ ≫ (S.read.map ((S.tag 1).map x) ⊗ₘ S.read.map ((S.tag 1).map y))
  rw [S.products_map]
  simp only [read,PreData.tag,fold_map]
  exact S.coherent.move_natural 1 (one_mul 1) rfl x y

omit [MonoidalLinear k D] in
theorem read_move {h l i : G} {A Y Z : D} (p : 1*h = 1) (q : h*l = i)
    (f : A ≅ S.data.mul h l Y Z) :
    S.read.map (S.tagIso q.symm f).hom ≫ (S.data.move l p rfl Y Z).hom =
      (S.data.R 1 i).map f.hom ≫ (S.data.move l p q Y Z).hom := by
  subst i
  change S.read.map ((S.tag _).map f.hom) ≫ _ = _
  simp only [read,PreData.tag,fold_map]

theorem δ_assoc (X Y Z : S.Neutral) :
    S.neutral.map (α_ X Y Z).inv ≫ (S.δ (X ⊗ Y) Z).hom ≫ (S.δ X Y).hom ▷ S.neutral.obj Z =
      (S.δ X (Y ⊗ Z)).hom ≫ S.neutral.obj X ◁ (S.δ Y Z).hom ≫ (α_ _ _ _).inv := by
  obtain ⟨⟨g,A⟩,p⟩ := X
  obtain ⟨⟨h,B⟩,q⟩ := Y
  obtain ⟨⟨l,C⟩,r⟩ := Z
  change g = 1 at p
  change h = 1 at q
  change l = 1 at r
  subst g h l
  have d : (1:G)*(1*1) = 1 := by simp
  have u := S.coherent.pair_pentagon 1 (one_mul (1:G)) rfl rfl (one_mul 1) d
    (mul_assoc 1 1 1) rfl A B C
  have t := S.read_move d (mul_assoc 1 1 1)
    (S.data.reassociate 1 (g := 1) (h := 1) rfl rfl A B C)
  have e (X Y Z : S.Neutral) :
      S.neutral.map (α_ X Y Z).inv = S.read.map (S.app X.obj Y.obj Z.obj).hom := by
    exact congrArg Iso.inv (show S.neutral.mapIso (α_ X Y Z) =
      S.read.mapIso (S.app X.obj Y.obj Z.obj).symm from Iso.ext rfl)
  rw [e,← assoc]
  refine Eq.trans (congrArg (· ≫ _) t) ?_
  rw [assoc]
  exact u

instance : S.neutral.Monoidal :=
  (coreMonoidalOfAssociativity S.neutral S.contraction.symm (fun X Y => (S.δ X Y).symm)
    (by
      intro X Y Z W f r
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
      exact (S.δ_natural f r).symm)
    (by
      intro X Y Z
      have h : S.neutral.mapIso (α_ X Y Z).symm ≪≫ S.δ (X ⊗ Y) Z ≪≫
          whiskerRightIso (S.δ X Y) (S.neutral.obj Z) =
          S.δ X (Y ⊗ Z) ≪≫ whiskerLeftIso (S.neutral.obj X) (S.δ Y Z) ≪≫
            (α_ _ _ _).symm := Iso.ext (S.δ_assoc X Y Z)
      simpa only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv, assoc] using congrArg Iso.inv h)).toMonoidal

end CatLib.CrossedSystem.LinearData
