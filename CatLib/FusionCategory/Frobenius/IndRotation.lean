/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:29:42 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Linear
public import CatLib.FusionCategory.Frobenius.HochschildComparison
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # Pivotal rotation of invariant vectors in the ind-completion

Only the original category needs duals. An invariant vector in a tensor
product factors through two representables. Filtered colimits of linear
Hom functors let us rotate at those finite stages independently of the
choice of factorization.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory MonoidalCategory Limits Opposite
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable (k : Type u) [Field k] {C : Type u} [SmallCategory C] [Abelian C] [Linear k C]
local notation "J" => Ind.yoneda (C := C)

/-- Linear evaluation on a representable commutes with filtered colimits. -/
theorem linear_preservesFiltered (A : C) :
    PreservesFilteredColimits ((linearCoyoneda k (Ind C)).obj (op ((J).obj A))) := by
  constructor
  intro I _ _
  have : PreservesColimitsOfShape I
      ((linearCoyoneda k (Ind C)).obj (op ((J).obj A)) ⋙ forget (ModuleCat k)) := by
    let := preservesFiltered A
    exact inferInstanceAs (PreservesColimitsOfShape I (coyoneda.obj (op ((J).obj A))))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat k))

variable [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (p : PivotalStructure C) {X X' Y Y' Z : Ind C} {A B : C}

abbrev invariants (C : Type u) [SmallCategory C] [Abelian C] [Linear k C]
    [MonoidalCategory C] :=
  (linearCoyoneda k (Ind C)).obj (op ((Ind.yoneda (C := C)).obj (𝟙_ C)))

instance : PreservesFilteredColimits (invariants k C) :=
  linear_preservesFiltered k (𝟙_ C)

/-- Rotation evaluated at finite points. -/
def rotateAt (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    ((J).obj (𝟙_ C) ⟶ (J).obj (A ⊗ B)) →ₗ[k] ((J).obj (𝟙_ C) ⟶ product Y X) where
  toFun f := (J).map (rotateForm p A B ((J).preimage f)) ≫ pair y x
  map_add' f g := by
    have e : (J).preimage (f + g) = (J).preimage f + (J).preimage g := by
      apply (J).map_injective
      simp
    rw [e, Frobenius.Hochschild.rotate_add, Functor.map_add, Preadditive.add_comp]
  map_smul' r f := by
    have e : (J).preimage (r • f) = r • (J).preimage f := by
      apply (J).map_injective
      simp
    rw [e, Frobenius.Hochschild.rotate_smul, Functor.map_smul, Linear.smul_comp]
    rfl

/-- A leg in the family defining rotation. -/
def rotateLeg (A B : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    (invariants k C).obj ((J).obj (A ⊗ B)) ⟶ (invariants k C).obj (product Y X) :=
  ModuleCat.ofHom (rotateAt k p x y)

theorem rotateLeg_map (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y)
    (v : 𝟙_ C ⟶ A ⊗ B) :
    rotateLeg k p A B x y ((J).map v) = (J).map (rotateForm p A B v) ≫ pair y x := by
  change (J).map (rotateForm p A B ((J).preimage ((J).map v))) ≫ pair y x = _
  rw [Functor.preimage_map]

/-- Descent of the rotation legs. -/
def rotationMap (X Y : Ind C) :
    (invariants k C).obj (product X Y) ⟶ (invariants k C).obj (product Y X) :=
  pairDesc (invariants k C) (rotateLeg k p) (by
    intro A A' B a x y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    obtain ⟨v,rfl⟩ := (J).map_surjective (show (J).obj (𝟙_ C) ⟶ (J).obj (A' ⊗ B) from f)
    change rotateLeg k p A B x y ((J).map v ≫ (J).map (a ▷ B)) =
      rotateLeg k p A' B ((J).map a ≫ x) y ((J).map v)
    rw [← Functor.map_comp, rotateLeg_map, rotateLeg_map, rotateForm_natural_first,
      Functor.map_comp, Category.assoc, pair_pre_right]) (by
    intro A B B' b x y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    obtain ⟨v,rfl⟩ := (J).map_surjective (show (J).obj (𝟙_ C) ⟶ (J).obj (A ⊗ B') from f)
    change rotateLeg k p A B x y ((J).map v ≫ (J).map (A ◁ b)) =
      rotateLeg k p A B' x ((J).map b ≫ y) ((J).map v)
    rw [← Functor.map_comp, rotateLeg_map, rotateLeg_map, rotateForm_natural_rest,
      Functor.map_comp, Category.assoc, pair_pre_left])

variable [LeftRigidCategory C] [BraidedCategory C]

/-- Move the initial block of an invariant tensor to the end. -/
def rotation (X Y : Ind C) :
    (𝟙_ (Ind C) ⟶ X ⊗ Y) →ₗ[k] (𝟙_ (Ind C) ⟶ Y ⊗ X) :=
  (rotationMap k p X Y).hom

theorem rotation_pair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y)
    (v : 𝟙_ C ⟶ A ⊗ B) :
    rotation k p X Y ((J).map v ≫ pair x y) = (J).map (rotateForm p A B v) ≫ pair y x := by
  change ((invariants k C).map (pair x y) ≫ rotationMap k p X Y) ((J).map v) = _
  rw [rotationMap, pair_pairDesc, rotateLeg_map]

theorem rotation_twice (f : 𝟙_ (Ind C) ⟶ X ⊗ Y) :
    rotation k p Y X (rotation k p X Y f) = f := by
  obtain ⟨A, B, x, y, v, rfl⟩ := exists_pair (X := X) (Y := Y) (S := 𝟙_ C) f
  rw [rotation_pair, rotation_pair, Frobenius.Hochschild.rotate_twice]

theorem rotation_first (g : X ⟶ X') (f : 𝟙_ (Ind C) ⟶ X ⊗ Y) :
    rotation k p X' Y (f ≫ g ▷ Y) = rotation k p X Y f ≫ Y ◁ g := by
  obtain ⟨A, B, x, y, v, rfl⟩ := exists_pair (X := X) (Y := Y) (S := 𝟙_ C) f
  change rotation k p X' Y (_ ≫ push g (𝟙 Y)) = _ ≫ push (𝟙 Y) g
  rw [Category.assoc, pair_push, Category.comp_id, rotation_pair, rotation_pair,
    Category.assoc, pair_push, Category.comp_id]

theorem rotation_rest (g : Y ⟶ Y') (f : 𝟙_ (Ind C) ⟶ X ⊗ Y) :
    rotation k p X Y' (f ≫ X ◁ g) = rotation k p X Y f ≫ g ▷ X := by
  obtain ⟨A, B, x, y, v, rfl⟩ := exists_pair (X := X) (Y := Y) (S := 𝟙_ C) f
  change rotation k p X Y' (_ ≫ push (𝟙 X) g) = _ ≫ push g (𝟙 X)
  rw [Category.assoc, pair_push, Category.comp_id, rotation_pair, rotation_pair,
    Category.assoc, pair_push, Category.comp_id]

/-- Successive rotations of the first and second factors rotate their tensor product. -/
theorem rotation_tensor (X Y Z : Ind C) (f : 𝟙_ (Ind C) ⟶ X ⊗ (Y ⊗ Z)) :
    rotation k p Y (Z ⊗ X) (rotation k p X (Y ⊗ Z) f ≫ (α_ Y Z X).hom) ≫
      (α_ Z X Y).hom = rotation k p (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv) := by
  obtain ⟨A, T, x, t, v, rfl⟩ := exists_pair (X := X) (Y := Y ⊗ Z) (S := 𝟙_ C) f
  obtain ⟨B, D, y, z, w, rfl⟩ := exists_pair (X := Y) (Y := Z) (S := T) t
  change rotation k p Y (Z ⊗ X) (rotation k p X (Y ⊗ Z) _ ≫ assoc Y Z X) ≫
    assoc Z X Y = rotation k p (X ⊗ Y) Z (_ ≫ assocInv X Y Z)
  rw [← pair_pre_right, ← Category.assoc, ← Functor.map_comp, rotation_pair,
    Category.assoc, pair_assoc, ← Category.assoc, ← Functor.map_comp, rotation_pair,
    Category.assoc, pair_assoc, ← Category.assoc, ← Functor.map_comp, rotateForm_tensor,
    Category.assoc _ _ (assocInv X Y Z), pair_assocInv, ← Category.assoc, ← Functor.map_comp, rotation_pair]

omit [RightRigidCategory C] [MonoidalPreadditive C] in
theorem invariant_pair (a : 𝟙_ (Ind C) ⟶ X) (b : 𝟙_ (Ind C) ⟶ Y) :
    Frobenius.Hochschild.pair a b = (J).map (λ_ (𝟙_ C)).inv ≫ pair a b := by
  have e : leftUnitInv (unit C) =
      (J).map (λ_ (𝟙_ C)).inv ≫ pair (𝟙 (unit C)) (𝟙 (unit C)) := by
    rw [← Category.id_comp (leftUnitInv (unit C)), leftUnitInv, comp_desc]
  change leftUnitInv (unit C) ≫ push a b = _
  rw [e, Category.assoc, pair_push, Category.id_comp, Category.id_comp]

theorem rotation_invariants (a : 𝟙_ (Ind C) ⟶ X) (b : 𝟙_ (Ind C) ⟶ Y) :
    rotation k p X Y (Frobenius.Hochschild.pair a b) = Frobenius.Hochschild.pair b a := by
  have e : rotateForm p (𝟙_ C) (𝟙_ C) (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by
    simpa [Frobenius.Hochschild.pair] using
      Frobenius.Hochschild.rotate_pair p (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))
  rw [invariant_pair, invariant_pair, rotation_pair, e]

end CatLib.IndTensor
