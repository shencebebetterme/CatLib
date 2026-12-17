/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:24:34 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Comultiplication

/-! # The associator acting on three fibers (EGNO 5.20)

The two tensor comparisons can be formed without an associativity axiom.
Transporting the associator in the source along them gives the top arrow
of (5.20). We express this as an automorphism of the right-associated
tensor product by first undoing the vector-space associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory.ExternalProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

set_option backward.isDefEq.respectTransparency false

/-- The left vertical composite of (5.20). -/
def quasiLeftTriple (X Y Z : C) :
    (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ≅ F.obj ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (J.tensorIso.app (X, Y)) (F.obj Z) ≪≫ J.tensorIso.app (X ⊗ Y, Z)

/-- The right vertical composite of (5.20). -/
def quasiRightTriple (X Y Z : C) :
    F.obj X ⊗ (F.obj Y ⊗ F.obj Z) ≅ F.obj (X ⊗ (Y ⊗ Z)) :=
  whiskerLeftIso (F.obj X) (J.tensorIso.app (Y, Z)) ≪≫ J.tensorIso.app (X, Y ⊗ Z)

/-- The discrepancy between the two ways of comparing a triple of fibers. -/
def quasiAssociatorIso (X Y Z : C) :
    F.obj X ⊗ (F.obj Y ⊗ F.obj Z) ≅ F.obj X ⊗ (F.obj Y ⊗ F.obj Z) :=
  (α_ (F.obj X) (F.obj Y) (F.obj Z)).symm ≪≫ quasiLeftTriple k F J X Y Z ≪≫
    F.mapIso (α_ X Y Z) ≪≫ (quasiRightTriple k F J X Y Z).symm

/-- Commutativity of diagram (5.20), before passage to the algebra. -/
@[reassoc]
theorem quasiAssociatorIso_compare (X Y Z : C) :
    (quasiAssociatorIso k F J X Y Z).hom ≫ (quasiRightTriple k F J X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ (quasiLeftTriple k F J X Y Z).hom ≫
      F.map (α_ X Y Z).hom := by
  simp only [quasiAssociatorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Naturality

variable {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

@[reassoc]
theorem quasiTensorIso_naturality :
    (F.map f ⊗ₘ F.map g) ≫ (J.tensorIso.app (X', Y')).hom =
      (J.tensorIso.app (X, Y)).hom ≫ F.map (f ⊗ₘ g) :=
  J.tensorIso.hom.naturality (Prod.mkHom f g)

@[reassoc]
theorem quasiLeftTriple_naturality :
    ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (quasiLeftTriple k F J X' Y' Z').hom =
      (quasiLeftTriple k F J X Y Z).hom ≫ F.map ((f ⊗ₘ g) ⊗ₘ h) := by
  simp only [quasiLeftTriple, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [tensorHom_comp_whiskerRight_assoc, quasiTensorIso_naturality,
    ← whiskerRight_comp_tensorHom_assoc, quasiTensorIso_naturality]
  rfl

@[reassoc]
theorem quasiRightTriple_naturality :
    (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) ≫ (quasiRightTriple k F J X' Y' Z').hom =
      (quasiRightTriple k F J X Y Z).hom ≫ F.map (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [quasiRightTriple, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [tensorHom_comp_whiskerLeft_assoc, quasiTensorIso_naturality,
    ← whiskerLeft_comp_tensorHom_assoc, quasiTensorIso_naturality]
  rfl

@[reassoc]
theorem quasiAssociatorIso_naturality :
    (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) ≫ (quasiAssociatorIso k F J X' Y' Z').hom =
      (quasiAssociatorIso k F J X Y Z).hom ≫ (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) := by
  apply (cancel_mono (quasiRightTriple k F J X' Y' Z').hom).mp
  rw [Category.assoc, Category.assoc, quasiAssociatorIso_compare,
    quasiRightTriple_naturality, quasiAssociatorIso_compare_assoc,
    associator_inv_naturality_assoc, quasiLeftTriple_naturality_assoc,
    ← F.map_comp, associator_naturality, F.map_comp]

end Naturality

/-- The comparisons form a natural automorphism of the triple external product. -/
def quasiAssociatorNatIso : F ⊠ (F ⊠ F) ≅ F ⊠ (F ⊠ F) :=
  NatIso.ofComponents (fun p => quasiAssociatorIso k F J p.1 p.2.1 p.2.2) (by
    intro p q f
    simpa only [externalProduct, externalProductBifunctor_obj_map, ← tensorHom_def] using
      quasiAssociatorIso_naturality k F J f.1 f.2.1 f.2.2)

end CatLib.FiberEnd
