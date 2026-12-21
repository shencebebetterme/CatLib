/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:56:47 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Homogeneous
public import CatLib.CategoryTheory.Linear.GeneratorComparison

/-! # Local equivalences for graded tensor functors

Restriction to the homogeneous objects is an equivalence of the
groupoids of linear tensor functors and monoidal natural isomorphisms.
The functors themselves need not be equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G]
    {B : Type (u+1)} [Category.{u} B] [Abelian B] [Linear k B]
    [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
    (γ : LinearGrading k C G) (δ : LinearGrading k B G)
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1

section
variable (k) (A B : Type (u+1)) [Category.{u} A] [Category.{u} B]
  [Preadditive A] [Preadditive B] [Linear k A] [Linear k B] [MonoidalCategory A] [MonoidalCategory B]

/-- Tensor functors satisfying an object condition, such as preserving degrees. -/
structure TensorMap (p : A → B → Prop) where
  functor : A ⥤ B
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [monoidal : functor.Monoidal]
  preserves : ∀ X, p X (functor.obj X)

attribute [instance] TensorMap.additive TensorMap.linear TensorMap.monoidal

variable {k A B} {p : A → B → Prop}

@[ext] structure Cell (F T : TensorMap k A B p) where
  iso : F.functor ≅ T.functor
  [compatible : iso.hom.IsMonoidal]

attribute [instance] Cell.compatible

instance : Groupoid (TensorMap k A B p) where
  Hom := Cell
  id F := { iso := Iso.refl F.functor, compatible := (inferInstance : NatTrans.IsMonoidal (𝟙 F.functor)) }
  comp a b := { iso := a.iso ≪≫ b.iso, compatible := (inferInstance : NatTrans.IsMonoidal (a.iso.hom ≫ b.iso.hom)) }
  inv a := { iso := a.iso.symm, compatible := (inferInstance : a.iso.inv.IsMonoidal) }
  id_comp a := Cell.ext (Iso.ext (Category.id_comp a.iso.hom))
  comp_id a := Cell.ext (Iso.ext (Category.comp_id a.iso.hom))
  assoc a b c := Cell.ext (Iso.ext (Category.assoc a.iso.hom b.iso.hom c.iso.hom))
  inv_comp a := Cell.ext (Iso.ext a.iso.inv_hom_id)
  comp_inv a := Cell.ext (Iso.ext a.iso.hom_inv_id)

end

abbrev GradedMaps := TensorMap k C B fun X Y =>
  ∀ g, γ.component g X → δ.component g Y

variable {A : Type (u+1)} [Category.{u} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A]

/-- A presentation of all homogeneous pieces by tensor generators. -/
structure Presentation (A : Type (u+1)) [Category.{u} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] where
  generators : TensorGenerators k A C
  degree : A → G
  member (X : A) : γ.component (degree X) (generators.functor.obj X)
  cover {g : G} (X : γ.Component g) :
    ∃ Y, degree Y = g ∧ Nonempty (generators.functor.obj Y ≅ X.obj)

def homogeneousPresentation : γ.Presentation γ.Homogeneous where
  generators := γ.homogeneousGenerators
  degree X := X.degree
  member X := X.member
  cover X := ⟨γ.tagComponent X,rfl,⟨Iso.refl _⟩⟩

variable {γ}
namespace Presentation
variable (J : γ.Presentation A)

abbrev Maps := TensorMap k A B fun X Y => δ.component (J.degree X) Y

def restrictMaps : γ.GradedMaps δ ⥤ J.Maps δ where
  obj F := { functor := J.generators.functor ⋙ F.functor
             preserves := fun X => F.preserves _ _ (J.member X) }
  map a := { iso := Functor.isoWhiskerLeft J.generators.functor a.iso
             compatible := (inferInstance : (Functor.whiskerLeft J.generators.functor a.iso.hom).IsMonoidal) }
  map_id _ := Cell.ext (Iso.ext (NatTrans.ext (funext fun _ => rfl)))
  map_comp _ _ := Cell.ext (Iso.ext (NatTrans.ext (funext fun _ => rfl)))

variable {δ}

def extendMap (F : J.Maps δ) : γ.GradedMaps δ where
  functor := J.generators.extend F.functor
  preserves X g hx := by
    obtain ⟨Y,rfl,⟨e⟩⟩ := J.cover ⟨X,hx⟩
    exact (δ.component _).prop_of_iso
      (((J.generators.restrictExtend F.functor).app Y).symm ≪≫
        (J.generators.extend F.functor).mapIso e) (F.preserves Y)

def extendMapCell (F : J.Maps δ) :
    Cell ((J.restrictMaps δ).obj (J.extendMap F)) F where
  iso := J.generators.restrictExtend F.functor
  compatible := (inferInstance :
    (J.generators.restrictExtend F.functor).hom.IsMonoidal)

variable (δ)

instance : (J.restrictMaps δ).IsEquivalence where
  faithful := ⟨by
    intro F T a b e
    apply Cell.ext
    apply Iso.ext
    apply J.generators.nat_ext
    intro X
    exact congrArg (fun u : Cell ((J.restrictMaps δ).obj F) ((J.restrictMaps δ).obj T) =>
      u.iso.hom.app X) e⟩
  full := ⟨by
    intro F T a
    obtain ⟨e,he,h⟩ := J.generators.extend_monoidal_iso
      (F := F.functor) (G := T.functor) a.iso
    exact ⟨{ iso := e, compatible := he },Cell.ext (Iso.ext (NatTrans.ext (funext h)))⟩⟩
  essSurj := ⟨fun F => ⟨J.extendMap F,⟨asIso (show _ ⟶ F from J.extendMapCell F)⟩⟩⟩

/-- Homogeneous presentation of the local equivalence in Galindo's Theorem 4.1. -/
def gradedMapEquivalence : γ.GradedMaps δ ≌ J.Maps δ :=
  (J.restrictMaps δ).asEquivalence

end Presentation
end CatLib.LinearGrading
