/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:05:53 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RepRecovery
public import CatLib.TensorCategory.Deequivariantization.DescentComparison

/-! # The projection formula for equivariant recovery

Under a central change of scalars from the regular algebra, free extension
of an equivariant object is still the induction of its carrier. Identifying
the image of the generator with the adjunction unit makes the comparison
natural, multiplicative, and compatible with the shifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory MonoidalCategory CategoricalGroupAction Limits CentralMonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]
    [MonoidalPreadditive C]
local notation "E" => EquivariantObject G C
local notation "a" => coinductionAdjunction G C
local notation "I" => induction G C
local notation "R" => regularAlgebra G C
local notation "J" => CategoryTheory.Equivalence.functor (recovery G C)

omit [RigidCategory C] [MonoidalPreadditive C] [MonoidalGroupAction G C] [MonoidalCategory C] in
/-- After the action comparison, the coinduction unit is invariant. -/
theorem coinduction_unit_shift (Z : E) (g : G) :
    (a).unit.app Z ≫ inductionShift C g Z.obj ≫ (I).map (Z.u g).hom = (a).unit.app Z := by
  apply coinduction_ext C
  rw [comp_hom, comp_hom, Category.assoc, Category.assoc, induction_map_counit,
    ← Category.assoc, ← Category.assoc, ← comp_hom, ← coinduction_homEquiv_symm,
    inductionShift_transpose, translateOut_apply, coinduction_homEquiv_symm]
  have h : ((a).unit.app Z).hom ≫ (a).counit.app Z.obj = 𝟙 Z.obj := (a).left_triangle_components Z
  erw [h, (act C g).map_id, Category.comp_id, Iso.inv_hom_id]
  rfl

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- Multiplication of two free generators agrees with the unit on a product. -/
theorem coinduction_unit_tensor (X Y : E) :
    ((a).unit.app X ⊗ₘ (a).unit.app Y) ≫ inductionTensorator G C X.obj Y.obj =
      (a).unit.app (X ⊗ Y) := by
  apply coinduction_ext C
  rw [comp_hom, Category.assoc, inductionTensorator_counit]
  change (((a).unit.app X).hom ⊗ₘ ((a).unit.app Y).hom) ≫ _ = _
  rw [tensorHom_comp_tensorHom]
  have h (Z : E) : ((a).unit.app Z).hom ≫ (a).counit.app Z.obj = 𝟙 Z.obj :=
    (a).left_triangle_components Z
  erw [h X, h Y, h (X ⊗ Y), id_tensorHom_id]
  rfl

variable {B : Mon (EquivariantObject G C)} [CentralMonObj B.X]
  (e : BaseChange (𝟭 (EquivariantObject G C)) (regularAlgebra G C) B)
local notation "T" => rightModuleMonad B.X
local notation "P" => ((J) ⋙ e.functor)

/-- Projection formula after the scalar identification. -/
def freeRecoveryIso (Z : E) : (T).free.obj Z ≅ (P).obj Z.obj :=
  e.freeIso Z ≪≫ e.functor.mapIso (freeInducedModuleIso G C Z)

@[reassoc] theorem freeRecoveryIso_generator (Z : E) :
    (T).η.app Z ≫ (freeRecoveryIso e Z).hom.f = (a).unit.app Z := by
  change _ ≫ (e.freeIso Z).hom.f ≫ (freeInducedModuleIso G C Z).hom.f = _
  erw [e.generator_freeIso_assoc, CategoryTheory.Functor.id_map, freeInducedModuleIso_unit]

/-- The comparison is natural on equivariant maps. -/
theorem freeRecoveryIso_natural {X Y : E} (f : X ⟶ Y) :
    (T).free.map f ≫ (freeRecoveryIso e Y).hom = (freeRecoveryIso e X).hom ≫ (P).map f.hom := by
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  change (T).η.app X ≫ (T).map f ≫ _ = _ ≫ _ ≫ ((J).map f.hom).f
  erw [← (T).η.naturality_assoc, freeRecoveryIso_generator, freeRecoveryIso_generator_assoc,
    recovery_map]
  exact (a).unit.naturality f

@[reassoc] theorem quotient_recovery_change (X Y : C) :
    tensorQuotient ((P).obj X) ((P).obj Y) ≫ (μ P X Y).f = inductionTensorator G C X Y := by
  change tensorQuotient (e.functor.obj ((J).obj X)) (e.functor.obj ((J).obj Y)) ≫
    (μ e.functor ((J).obj X) ((J).obj Y)).f ≫ (μ (J) X Y).f = _
  rw [e.quotient_μ_assoc]
  change 𝟙 _ ≫ tensorQuotient ((J).obj X) ((J).obj Y) ≫ _ = _
  rw [Category.id_comp, quotient_recovery_tensorator]

/-- Tensor compatibility on underlying modules, in cotensorator form. -/
theorem freeRecoveryIso_tensor (X Y : E) :
    δ (T).free X Y ≫ ((freeRecoveryIso e X).hom ⊗ₘ (freeRecoveryIso e Y).hom) ≫
      μ P X.obj Y.obj = (freeRecoveryIso e (X ⊗ Y)).hom := by
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  rw [generator_free_δ_assoc, tensorQuotient_natural_assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, freeRecoveryIso_generator, freeRecoveryIso_generator,
    quotient_recovery_change, freeRecoveryIso_generator]
  exact coinduction_unit_tensor X Y

end CatLib.EquivariantObject
