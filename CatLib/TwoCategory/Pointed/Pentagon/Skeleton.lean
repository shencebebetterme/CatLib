/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:08 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Monoid
public import CatLib.TwoCategory.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-! # The pointed scalar 2-groupoid

The invertible skeleton has one object per degree, one arrow between
equal degrees and a fixed abelian group of scalar 2-automorphisms.
The tensor pseudofunctor multiplies degrees and scalar 2-cells.
The untwisted tensor is a Gray monoid, with a separate pentagonator
added in the next module.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans

universe u v w
variable {G : Type u} {H : Type w} {A : Type v}

/-- The object of degree `degree : G` with scalar group `A`. -/
@[ext] structure Vertex (G : Type u) (A : Type v) where
  degree : G

/-- A 1-cell records an equality of degrees. -/
structure Arrow (x y : Vertex G A) : Type where
  eq : x.degree = y.degree

instance (x y : Vertex G A) : Subsingleton (Arrow x y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

instance : Quiver (Vertex G A) where Hom := Arrow

variable [CommGroup A]

instance arrowCategory (x y : Vertex G A) : Category.{v} (Arrow x y) where
  Hom _ _ := A
  id _ := 1
  comp a b := a * b
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- The invertible 2-cell labelled by `a` has inverse labelled by `a⁻¹`. -/
def cell {x y : Vertex G A} {f g : Arrow x y} (a : A) : f ≅ g where
  hom := a
  inv := a⁻¹
  hom_inv_id := mul_inv_cancel a
  inv_hom_id := inv_mul_cancel a

instance vertexBicategory : Bicategory.{v,0} (Vertex G A) where
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  homCategory := arrowCategory
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := cell 1
  leftUnitor _ := cell 1
  rightUnitor _ := cell 1
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  comp_whiskerLeft _ _ _ _ η := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  whiskerRight_comp η _ _ := by change (η : A) = (1 : A)⁻¹ * ((η : A) * 1); simp
  whisker_assoc _ _ _ η _ := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  whisker_exchange η θ := mul_comm (θ : A) (η : A)
  pentagon _ _ _ _ := by change (1 : A) * (1 * 1) = 1 * 1; simp
  triangle _ _ := one_mul (1 : A)

instance vertexStrict : Bicategory.Strict (Vertex G A) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext rfl
  rightUnitor_eqToIso _ := Iso.ext rfl
  associator_eqToIso _ _ _ := Iso.ext rfl

/-- Every 1-cell is an equivalence since its endpoints coincide. -/
def arrowEquivalence {x y : Vertex G A} (f : x ⟶ y) : Bicategory.Equivalence x y :=
  .mkOfAdjointifyCounit (f := f) (g := ⟨f.eq.symm⟩) (cell 1) (cell 1)

/-- An arbitrary change of degrees fixes the scalars. -/
def relabel (A : Type v) [CommGroup A] (f : G → H) :
    Vertex G A ⥤ᵖ Vertex H A where
  obj x := ⟨f x.degree⟩
  map a := ⟨congrArg f a.eq⟩
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := cell 1
  mapComp _ _ := cell 1
  map₂_whisker_left _ _ _ η := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  map₂_whisker_right η _ := by change (η : A) = 1 * ((η : A) * (1 : A)⁻¹); simp
  map₂_associator _ _ _ := by
    change (1 : A) = 1 * (1 * (1 * (1⁻¹ * 1⁻¹)))
    simp
  map₂_left_unitor _ := by change (1 : A) = 1 * (1 * 1); simp
  map₂_right_unitor _ := by change (1 : A) = 1 * (1 * 1); simp

/-- Relabelling is a biequivalence exactly for bijections of degrees. -/
theorem relabel_biequivalence_iff (A : Type v) [CommGroup A] (f : G → H) :
    IsBiequivalence (relabel A f) ↔ Function.Bijective f := by
  constructor
  · intro e
    constructor
    · intro a b h
      let F := (relabel A f).mapFunctor ⟨a⟩ ⟨b⟩
      let : F.IsEquivalence := e.onHom _ _
      exact (F.objPreimage ⟨h⟩).eq
    · intro y
      obtain ⟨x, ⟨u⟩⟩ := e.onObjects ⟨y⟩
      exact ⟨x.degree, u.hom.eq⟩
  · intro hf
    constructor
    · intro x y
      exact {
        full := ⟨fun a => ⟨a,rfl⟩⟩
        faithful := ⟨fun h => h⟩
        essSurj := ⟨fun a => ⟨⟨hf.1 a.eq⟩, ⟨cell 1⟩⟩⟩ }
    · intro y
      obtain ⟨x, h⟩ := hf.2 y.degree
      exact ⟨⟨x⟩, ⟨arrowEquivalence ⟨h⟩⟩⟩

variable (G A) [Monoid G]

/-- The tensor pseudofunctor on degrees is `(x,y) ↦ x * y`.
It takes a pair of scalar 2-cells to their product. -/
def tensor : Vertex G A × Vertex G A ⥤ᵖ Vertex G A where
  obj x := ⟨x.1.degree * x.2.degree⟩
  map f := ⟨congrArg₂ (· * ·) f.1.eq f.2.eq⟩
  map₂ η := (η.1 : A) * (η.2 : A)
  map₂_id _ := one_mul (1 : A)
  map₂_comp η θ := mul_mul_mul_comm (η.1 : A) (θ.1 : A) (η.2 : A) (θ.2 : A)
  mapId _ := cell 1
  mapComp _ _ := cell 1
  map₂_whisker_left _ _ _ η := by
    change (η.1 : A) * (η.2 : A) = 1 * (((η.1 : A) * (η.2 : A)) * (1 : A)⁻¹)
    simp
  map₂_whisker_right η _ := by
    change (η.1 : A) * (η.2 : A) = 1 * (((η.1 : A) * (η.2 : A)) * (1 : A)⁻¹)
    simp
  map₂_associator _ _ _ := by
    change (1 : A) * 1 = 1 * (1 * (1 * (1⁻¹ * 1⁻¹)))
    simp
  map₂_left_unitor _ := by change (1 : A) * 1 = 1 * (1 * 1); simp
  map₂_right_unitor _ := by change (1 : A) * 1 = 1 * (1 * 1); simp

end CatLib.TwoCategory.Pointed.Pentagon
