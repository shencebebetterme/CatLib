/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:16:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorPermutation
public import CatLib.RepresentationTheory.RectangularProjector
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Rectangular Schur functors

The image of the normalized Young symmetrizer is functorial by naturality
of the action. Its invariant-tensor description is in `SchurInvariants`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open CategoryTheory Limits MonoidalCategory AlternatingPower TensorPermutation
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [SymmetricCategory C] (m n : ℕ)

/-- Apply the normalized rectangular Young symmetrizer to the tensor power. -/
def project (X : C) : obj X (m*n) ⟶ obj X (m*n) :=
  (action k X finProdFinEquiv (projector k m n)).asHom

theorem project_idem (X : C) : project k m n X ≫ project k m n X = project k m n X := by
  rw [project, ← End.mul_asHom, ← map_mul, projector_idem]

theorem project_natural {X Y : C} (f : X ⟶ Y) :
    project k m n X ≫ map f (m*n) = map f (m*n) ≫ project k m n Y :=
  action_natural k f finProdFinEquiv (projector k m n)

@[reassoc (attr := simp)] theorem inclusion_project (X : C) :
    image.ι (project k m n X) ≫ project k m n X = image.ι (project k m n X) := by
  apply (cancel_epi (factorThruImage (project k m n X))).mp
  rw [← Category.assoc, image.fac, project_idem]

/-- The inclusion of the image followed by the canonical projection is the identity. -/
@[simp] theorem inclusion_retract (X : C) :
    image.ι (project k m n X) ≫ factorThruImage (project k m n X) = 𝟙 _ := by
  apply (cancel_mono (image.ι (project k m n X))).mp
  rw [Category.assoc, image.fac, inclusion_project, Category.id_comp]

variable {X Y : C}

/-- The induced morphism between the images of the projectors. -/
def schurMap (f : X ⟶ Y) : image (project k m n X) ⟶ image (project k m n Y) :=
  image.ι _ ≫ map f (m*n) ≫ factorThruImage _

@[reassoc (attr := simp)] theorem schurMap_ι (f : X ⟶ Y) :
    schurMap k m n f ≫ image.ι (project k m n Y) = image.ι (project k m n X) ≫ map f (m*n) := by
  rw [schurMap, Category.assoc, Category.assoc, image.fac, ← project_natural, inclusion_project_assoc]

omit [Abelian C] [Linear k C] [SymmetricCategory C] in
private theorem tensor_id (X : C) (d : ℕ) : map (𝟙 X) d = 𝟙 _ := by
  induction d with
  | zero => rfl
  | succ d ih => rw [map, ih, id_tensorHom, whiskerLeft_id]; rfl

omit [Abelian C] [Linear k C] [SymmetricCategory C] in
private theorem tensor_comp {Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (d : ℕ) :
    map (f ≫ g) d = map f d ≫ map g d := by
  induction d with
  | zero => simp [map]
  | succ d ih => rw [map, map, map, tensorHom_comp_tensorHom, ih]

/-- The Schur functor of the partition `shape m n`, realized by its Young projector. -/
def schur : C ⥤ C where
  obj X := image (project k m n X)
  map f := schurMap k m n f
  map_id X := by
    apply (cancel_mono (image.ι (project k m n X))).mp
    rw [schurMap_ι, tensor_id, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply (cancel_mono (image.ι (project k m n Z))).mp
    rw [schurMap_ι, Category.assoc, schurMap_ι, schurMap_ι_assoc, tensor_comp]

theorem schur_isZero_of_project_eq_zero (h : project k m n X = 0) :
    IsZero ((schur k m n).obj X) := by
  refine IsZero.of_epi_eq_zero (factorThruImage (project k m n X)) ?_
  apply (cancel_mono (image.ι (project k m n X))).mp
  rw [image.fac, zero_comp, h]

end CatLib.RectangularTableau
