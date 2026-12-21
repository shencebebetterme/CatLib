/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:10:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Generators
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Projection onto a direct summand is both adjoints of the inclusion -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing.Decomposition
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}
    {ι : Type*} {P : ι → Topologizing M} (D : Decomposition P) (i : ι)

def pieceObj (X : M) : (P i).obj.FullSubcategory :=
  ⟨(D.split i X).choose,(D.split i X).choose_spec.1⟩

def out (X : M) : X ⟶ (D.pieceObj i X).obj := (D.split i X).choose_spec.2.choose

def inc (X : M) : (D.pieceObj i X).obj ⟶ X :=
  (D.split i X).choose_spec.2.choose_spec.choose

@[reassoc] theorem inc_out (X : M) : D.inc i X ≫ D.out i X = 𝟙 _ :=
  (D.split i X).choose_spec.2.choose_spec.choose_spec.1

theorem out_inc (X : M) : D.out i X ≫ D.inc i X = (D.π i).app X :=
  (D.split i X).choose_spec.2.choose_spec.choose_spec.2

@[reassoc] theorem inc_proj (X : M) : D.inc i X ≫ (D.π i).app X = D.inc i X := by
  rw [← D.out_inc,← assoc,D.inc_out,id_comp]

@[reassoc] theorem proj_out (X : M) : (D.π i).app X ≫ D.out i X = D.out i X := by
  erw [← D.out_inc,assoc,D.inc_out,comp_id]

def project : M ⥤ (P i).obj.FullSubcategory where
  obj := D.pieceObj i
  map {X Y} f := (P i).obj.homMk (D.inc i X ≫ f ≫ D.out i Y)
  map_id X := (P i).obj.hom_ext (by dsimp; rw [id_comp,D.inc_out])
  map_comp {X Y Z} f g := by
    apply (P i).obj.hom_ext
    change _ = (D.inc i X ≫ f ≫ D.out i Y) ≫ D.inc i Y ≫ g ≫ D.out i Z
    simp only [assoc]
    erw [← assoc (D.out i Y),D.out_inc,(D.π i).naturality_assoc,D.inc_proj_assoc]
    rfl

@[reassoc] theorem out_natural (f : X ⟶ Y) :
    D.out i X ≫ ((D.project i).map f).hom = f ≫ D.out i Y := by
  change _ ≫ D.inc i X ≫ _ = _
  erw [← assoc,D.out_inc,← (D.π i).naturality_assoc,D.proj_out]
  rfl

@[reassoc] theorem inc_natural (f : X ⟶ Y) :
    ((D.project i).map f).hom ≫ D.inc i Y = D.inc i X ≫ f := by
  change (D.inc i X ≫ f ≫ D.out i Y) ≫ D.inc i Y = _
  erw [assoc,assoc,D.out_inc,(D.π i).naturality,D.inc_proj_assoc]
  rfl

def left : D.project i ⊣ (P i).obj.ι :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := {
      toFun f := D.out i X ≫ f.hom
      invFun g := (P i).obj.homMk (D.inc i X ≫ g)
      left_inv f := (P i).obj.hom_ext (D.inc_out_assoc i X f.hom)
      right_inv g := by
        change _ ≫ D.inc i X ≫ g = _
        erw [← assoc,D.out_inc,← (D.π i).naturality,(D.grade i Y.obj).mpr Y.property,comp_id]
        rfl }
    homEquiv_naturality_left_symm := by
      intro X Y Z f g
      apply (P i).obj.hom_ext
      exact (D.inc_natural_assoc i f g).symm
    homEquiv_naturality_right := by intros; exact (assoc _ _ _).symm }

def right : (P i).obj.ι ⊣ D.project i :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := {
      toFun f := (P i).obj.homMk (f ≫ D.out i Y)
      invFun g := g.hom ≫ D.inc i Y
      left_inv f := by
        change (f ≫ D.out i Y) ≫ _ = _
        erw [assoc,D.out_inc,(D.π i).naturality,(D.grade i X.obj).mpr X.property,id_comp]
        rfl
      right_inv g := (P i).obj.hom_ext (by
        change (g.hom ≫ _) ≫ _ = _
        erw [assoc,D.inc_out,comp_id]) }
    homEquiv_naturality_left_symm := by intros; exact assoc _ _ _
    homEquiv_naturality_right := by
      intro X Y Z f g
      apply (P i).obj.hom_ext
      change (f ≫ g) ≫ D.out i Z = (f ≫ D.out i Y) ≫ ((D.project i).map g).hom
      rw [assoc,assoc,D.out_natural] }

instance : (D.project i).IsLeftAdjoint := (D.left i).isLeftAdjoint
instance : (D.project i).IsRightAdjoint := (D.right i).isRightAdjoint

end CatLib.Topologizing.Decomposition
