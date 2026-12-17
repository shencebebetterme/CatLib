/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:35:41 +08:00
-/
module

public import CatLib.TensorCategory.DeligneAssociator
public import CatLib.CategoryTheory.Monoidal.ExteriorCoherence

/-! # Coherent tensor structure on the Deligne product (EGNO 4.6.1)

The triangle and pentagon are equalities of transformations between
separately right exact linear functors. Check each on exterior products
by comparison with the original unitors and associators.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Functor MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,u} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory k D]

local notation "J" => T.tensor.obj
local notation "M" => T.multiplication
local notation "μ" => T.multiplicationIso

open MonoidalCategory.ofBifunctor Limits

private theorem comp_rex {F G : P ⥤ P} (h : rightExactLinear k P P F)
    (g : rightExactLinear k P P G) : rightExactLinear k P P (F ⋙ G) :=
  rightExactLinear_comp k P h g

private theorem source_rex :
    IsRightExactQuadrilinear (k := k) (Pentagon.source (M)) := by
  have h := T.multiplication_bilinear
  exact ⟨fun x => ⟨fun y => ⟨fun z => h.1 _, fun w => comp_rex (h.1 _) (h.2 w)⟩,
    fun z w => comp_rex (h.1 x) (comp_rex (h.2 z) (h.2 w))⟩,
    fun y z w => comp_rex (h.2 y) (comp_rex (h.2 z) (h.2 w))⟩

private theorem target_rex :
    IsRightExactQuadrilinear (k := k) (Pentagon.target (M)) := by
  have h := T.multiplication_bilinear
  exact ⟨fun x => ⟨fun y => ⟨fun z => comp_rex (comp_rex (h.1 z) (h.1 y)) (h.1 x),
    fun w => comp_rex (comp_rex (h.2 w) (h.1 y)) (h.1 x)⟩,
    fun z w => comp_rex (h.2 _) (h.1 x)⟩, fun y z w => h.2 _⟩

/-- The pentagon holds on all quadruples, including non-exterior inputs. -/
theorem productPentagon : Pentagon.firstMap (M) T.productAssociator =
    Pentagon.secondMap (M) T.productAssociator := by
  apply T.hom₄_ext T.source_rex T.target_rex
  exact ExteriorCoherence.pentagon (J) (M) (μ) T.productAssociator T.productAssociator_hom

/-- The triangle for the exterior unit holds on every pair of objects. -/
theorem productTriangle :
    Triangle.firstMap (M) T.productUnit T.productAssociator T.productLeftUnitor =
    Triangle.secondMap (M) T.productUnit T.productRightUnitor := by
  have h := T.multiplication_bilinear
  have s : IsRightExactBilinear (k := k) (Triangle.source (M) T.productUnit) :=
    ⟨fun _ => h.1 _, fun y => comp_rex (h.2 T.productUnit) (h.2 y)⟩
  apply T.hom₂_ext s h
  intro x y
  change ((T.productAssociator.hom.app ((J).obj x)).app T.productUnit).app ((J).obj y) ≫
    ((M).obj ((J).obj x)).map (T.productLeftUnitor.hom.app ((J).obj y)) =
    ((M).flip.obj ((J).obj y)).map (T.productRightUnitor.hom.app ((J).obj x))
  rw [productLeftUnitor_hom, productRightUnitor_hom]
  exact ExteriorCoherence.triangle (J) (M) (μ) T.productAssociator T.productAssociator_hom x y

/-- The monoidal category structure on a Deligne product of multiring categories. -/
@[instance_reducible] def productMonoidal : MonoidalCategory P :=
  MonoidalCategory.ofBifunctor (M) T.productUnit T.productAssociator
    T.productLeftUnitor T.productRightUnitor T.productPentagon T.productTriangle

/-- The exterior functor is strong monoidal for the new product. -/
@[instance_reducible] def productExteriorMonoidal :
    letI := T.productMonoidal
    (J).Monoidal := by
  letI := T.productMonoidal
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun x y => ((μ).app x).app y
    μIso_hom_natural_left := ExteriorCoherence.natural_right (J) (M) (μ)
    μIso_hom_natural_right := fun x f => ExteriorCoherence.natural_left (J) (M) (μ) x f
    associativity := fun x y z => (T.productAssociator_hom x y z).symm
    left_unitality := fun x => by
      rw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      exact T.productLeftUnitor_hom x
    right_unitality := fun x => by
      rw [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact T.productRightUnitor_hom x }

attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- The new tensor product is additive in each variable. -/
theorem productMonoidalPreadditive :
    letI := T.productMonoidal
    MonoidalPreadditive P := by
  let := T.productMonoidal
  let (x : P) : ((M).obj x).Additive := by
    let : PreservesFiniteColimits ((M).obj x) := (T.multiplication_bilinear.1 x).1
    exact Functor.additive_of_preservesBinaryBiproducts _
  let (y : P) : ((M).flip.obj y).Additive := by
    let : PreservesFiniteColimits ((M).flip.obj y) := (T.multiplication_bilinear.2 y).1
    exact Functor.additive_of_preservesBinaryBiproducts _
  exact {
    whiskerLeft_zero := fun {x _ _} => ((M).obj x).map_zero _ _
    zero_whiskerRight := fun {x _ _} => ((M).flip.obj x).map_zero _ _
    whiskerLeft_add := fun {x _ _} f g => ((M).obj x).map_add (f := f) (g := g)
    add_whiskerRight := fun {x _ _} f g => ((M).flip.obj x).map_add (f := f) (g := g) }

/-- Scalars act on the two tensor arguments in the same way. -/
theorem productMonoidalLinear :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    MonoidalLinear k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  exact {
    whiskerLeft_smul := fun x {_ _} r f => (T.multiplication_bilinear.1 x).2.map_smul f r
    smul_whiskerRight := fun r {_ _} f x => (T.multiplication_bilinear.2 x).2.map_smul f r }

end CatLib.DeligneTensorProduct
