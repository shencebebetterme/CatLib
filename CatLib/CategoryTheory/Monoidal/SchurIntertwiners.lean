/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:19:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RectangularSchur
public import CatLib.RepresentationTheory.SpechtDuality

/-! # Matrix coefficients of a rectangular Schur functor

A morphism to the Young summand determines an intertwiner on the whole
Specht left ideal. The inverse evaluates at its primitive idempotent.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open CategoryTheory Limits Equiv AlternatingPower TensorPermutation
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [SymmetricCategory C] (m n : ℕ) (X Y : C)
local notation "G" => Perm (Box m n)
local notation "j" => MonoidAlgebra.of k (Perm (Box m n))
local notation "a" => action k X (finProdFinEquiv (m := m) (n := n))

/-- Postcomposition gives the action of the permutation group on the points
of the tensor power with values in an object `Y`. -/
def points : Representation k (G) (Y ⟶ obj X (m*n)) where
  toFun g := Linear.rightComp k Y ((a) ((j) g)).asHom
  map_one' := by
    ext u
    simp only [map_one, Linear.rightComp_apply, End.one_asHom, Category.comp_id,
      Module.End.one_apply]
  map_mul' g h := by ext; simp only [map_mul, End.mul_asHom, Linear.rightComp_apply,
    Module.End.mul_apply, Category.assoc]

variable [CharZero k]

/-- The intertwiner induced by a map to the Young summand. -/
def intertwine (f : Y ⟶ (schur k m n).obj X) :
    (rep k m n).IntertwiningMap (points k m n X Y) where
  toLinearMap :=
    { toFun := fun v => f ≫ image.ι (project k m n X) ≫ ((a) v.val).asHom
      map_add' := by
        intro v w
        simp only [Submodule.coe_add, map_add, End.add_asHom, Preadditive.comp_add]
      map_smul' := by
        intro r v
        simp only [Submodule.coe_smul_of_tower, map_smul, End.smul_asHom,
          RingHom.id_apply, Linear.comp_smul] }
  isIntertwining' g := by
    ext v
    change f ≫ image.ι _ ≫ ((a) ((j) g * v.val)).asHom =
      (f ≫ image.ι _ ≫ ((a) v.val).asHom) ≫ ((a) ((j) g)).asHom
    rw [map_mul, End.mul_asHom, Category.assoc, Category.assoc]

omit [CharZero k] in
/-- The intertwining equation extended linearly to the group algebra. -/
theorem intertwine_smul (t : (rep k m n).IntertwiningMap (points k m n X Y))
    (u : k[G]) (v : specht k m n) : t (u • v) = t v ≫ ((a) u).asHom := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs =>
    rw [add_smul, map_add, hr, hs, map_add, End.add_asHom, Preadditive.comp_add]
  | single g b =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def,
      smul_assoc, map_smul t b, map_smul (a), End.smul_asHom, Linear.comp_smul]
    exact congrArg (b • ·) (Representation.IntertwiningMap.isIntertwining _ _ t g v)

/-- Evaluating the intertwiner at the projector and projecting onto its image. -/
def evaluate (t : (rep k m n).IntertwiningMap (points k m n X Y)) :
    Y ⟶ (schur k m n).obj X :=
  t ⟨_,projector_mem k m n⟩ ≫ factorThruImage (project k m n X)

theorem evaluate_ι (t : (rep k m n).IntertwiningMap (points k m n X Y)) :
    evaluate k m n X Y t ≫ image.ι (project k m n X) = t ⟨_,projector_mem k m n⟩ := by
  rw [evaluate, Category.assoc, image.fac, project, ← intertwine_smul]
  exact congrArg t (Subtype.ext (projector_idem k m n))

/-- The functor of points of the Young summand is the multiplicity space
of the irreducible representation of the rectangular tableau. -/
def homIntertwiners :
    (Y ⟶ (schur k m n).obj X) ≃ₗ[k] (rep k m n).IntertwiningMap (points k m n X Y) where
  toFun := intertwine k m n X Y
  invFun := evaluate k m n X Y
  left_inv f := by
    change (f ≫ image.ι (project k m n X) ≫ project k m n X) ≫ factorThruImage _ = f
    rw [inclusion_project, Category.assoc, inclusion_retract]
    exact Category.comp_id f
  right_inv t := by
    ext v
    change evaluate k m n X Y t ≫ image.ι (project k m n X) ≫ ((a) v.val).asHom = t v
    rw [← Category.assoc, evaluate_ι, ← intertwine_smul]
    exact congrArg t (Subtype.ext (mul_projector k m n v))
  map_add' f g := by
    ext v
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := by
    ext v
    change (r • f) ≫ image.ι _ ≫ ((a) v.val).asHom = r • (f ≫ image.ι _ ≫ ((a) v.val).asHom)
    rw [Linear.smul_comp]

end CatLib.RectangularTableau
