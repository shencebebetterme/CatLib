/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:22:47 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.Pairings

/-! # The isometry functor of points

For every supercommutative algebra A, take the subgroup of GL(V)(A)
preserving the extended form. The defining representation carries
this form in the representation category itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits OrientedBrauer
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {V : C} (b : V ⊗ V ⟶ 𝟙_ C)

/-- A-linear automorphisms preserving the base change of the pairing. -/
def isometries (A : CommMon C) : Subgroup (Aut ((free A).obj V)) where
  carrier := { g | product g.asIso.hom g.asIso.hom ≫ (free A).map b = (free A).map b }
  one_mem' := by
    change product (𝟙 _) (𝟙 _) ≫ _ = _
    rw [product, id_tensorHom_id, Category.id_comp, δ_μ, Category.id_comp]
  mul_mem' := by
    intro g h hg hh
    change product (h.asIso.hom ≫ g.asIso.hom) (h.asIso.hom ≫ g.asIso.hom) ≫ _ = _
    rw [← product_comp, Category.assoc]
    exact (congrArg (product h.asIso.hom h.asIso.hom ≫ ·) hg).trans hh
  inv_mem' := by
    intro g hg
    change product g.asIso.inv g.asIso.inv ≫ (free A).map b = (free A).map b
    have eq : product g.asIso.hom g.asIso.hom ≫ (free A).map b = (free A).map b := hg
    conv_lhs => rhs; rw [← eq]
    rw [← Category.assoc, product_comp, g.asIso.inv_hom_id, product, id_tensorHom_id,
      Category.id_comp, δ_μ, Category.id_comp]

/-- Isometries extend along every map of coefficient algebras. -/
def isometriesMap {A B : CommMon C} (u : A ⟶ B) :
    isometries b A →* isometries b B :=
  ((changeAut u V).comp (isometries b A).subtype).codRestrict (isometries b B) fun g => by
    change product (change u g.val.asIso.hom) (change u g.val.asIso.hom) ≫
      (free B).map b = (free B).map b
    rw [← change_product, ← change_map u b, ← change_comp]
    exact congrArg (change u) g.property

/-- The isometry group functor, including orthosymplectic groups in sVec. -/
def isometryGroup : CommMon C ⥤ GrpCat.{v} where
  obj A := GrpCat.of (isometries b A)
  map u := GrpCat.ofHom (isometriesMap b u)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact Subtype.ext (changeAut_id g.val)
  map_comp u v := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact Subtype.ext (changeAut_trans u v g.val).symm

/-- The defining action of the isometry group. -/
def isometryRep : Rep (isometryGroup b) where
  V := V
  act A g := (show isometries b A from g).val.asIso.hom
  one _ := rfl
  mul _ _ _ := rfl
  natural _ _ := rfl

variable {k : Type*} [CommRing k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {t s : k}

/-- Lift a nondegenerate form to the defining representation. -/
def invariantForm (P : SignedForm t s C) : SignedForm t s (Rep (isometryGroup P.bilinear)) :=
  letI : ExactPairing (isometryRep P.bilinear).V P.Y := P.pair
  (isometryRep P.bilinear).signed P.Y P.self P.dimension P.symmetry
    (fun A g => (show isometries P.bilinear A from g).property)

end CatLib.Supergroup
