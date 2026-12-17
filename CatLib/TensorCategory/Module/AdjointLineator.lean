/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:37:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.RigidLineator
public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints

/-! # Adjunctions of module functors

For `F ⊣ G`, the mate of the oplax lineator of `F` gives
`X ⊙ G(n) → G(X ⊙ n)`. A right-rigid acting category makes this lineator invertible.
The unit and counit then belong to the module functor categories.
See EGNO, §7.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleAdjunction
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F : M ⥤ N} {G : N ⥤ M}
  (a : F ⊣ G) [F.OplaxLeftLinear C]

/-- The mate of `F(X ⊙ G(n)) → X ⊙ F(G(n)) → X ⊙ n` is the right adjoint's lineator. -/
def lineator (X : C) (n : N) : X ⊙ₗ G.obj n ⟶ G.obj (X ⊙ₗ n) :=
  (a.homEquiv _ _) (δₗ F X (G.obj n) ≫ X ⊴ₗ a.counit.app n)

@[reassoc] theorem lineator_counit (X : C) (n : N) :
    F.map (lineator a X n) ≫ a.counit.app (X ⊙ₗ n) = δₗ F X (G.obj n) ≫ X ⊴ₗ a.counit.app n := by
  exact (a.homEquiv _ _).symm_apply_apply _

private theorem counit_natural {x y : N} (f : x ⟶ y) :
    F.map (G.map f) ≫ a.counit.app y = a.counit.app x ≫ f := a.counit.naturality f

/-- The right adjoint of an oplax module functor is lax, for any monoidal action. -/
@[instance_reducible] def rightAdjointLax : G.LaxLeftLinear C where
  μₗ := lineator a
  μₗ_naturality_left {X Y} f n := by
    apply (a.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, lineator_counit,
      δₗ_naturality_left_assoc]
    rw [counit_natural a, lineator_counit_assoc, action_exchange]
  μₗ_naturality_right X {n n'} f := by
    apply (a.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, lineator_counit,
      δₗ_naturality_right_assoc]
    rw [counit_natural a, lineator_counit_assoc, ← actionHomRight_comp,
      counit_natural a, actionHomRight_comp]
  μₗ_associativity X Y n := by
    apply (a.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, lineator_counit,
      δₗ_naturality_right_assoc]
    rw [counit_natural a, lineator_counit_assoc, ← actionHomRight_comp,
      lineator_counit, actionHomRight_comp, ← δₗ_associativity_assoc]
    simp
  μₗ_unitality n := by
    apply (a.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    rw [counit_natural a, lineator_counit_assoc, ← actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc]

/-- In a right-rigid action the right adjoint is a strong module functor, with
the counit mate as its tensor comparison. -/
@[instance_reducible] def rightAdjointLinear [RightRigidCategory C] : G.LeftLinear C := by
  letI := rightAdjointLax (C := C) a
  exact ModuleLineator.strong G

section Left
omit [F.OplaxLeftLinear C]
variable [G.LaxLeftLinear C]

/-- The left adjoint's oplax comparison is the mate of
`X ⊙ m → X ⊙ G(Fm) → G(X ⊙ Fm)`. -/
def colineator (X : C) (m : M) : F.obj (X ⊙ₗ m) ⟶ X ⊙ₗ F.obj m :=
  (a.homEquiv _ _).symm (X ⊴ₗ a.unit.app m ≫ μₗ G X (F.obj m))

@[reassoc] theorem unit_colineator (X : C) (m : M) :
    a.unit.app (X ⊙ₗ m) ≫ G.map (colineator a X m) = X ⊴ₗ a.unit.app m ≫ μₗ G X (F.obj m) :=
  (a.homEquiv _ _).apply_symm_apply _

private theorem unit_natural {x y : M} (f : x ⟶ y) :
    f ≫ a.unit.app y = a.unit.app x ≫ G.map (F.map f) := a.unit.naturality f

/-- The left adjoint of a lax module functor has a canonical oplax structure. -/
@[instance_reducible] def leftAdjointOplax : F.OplaxLeftLinear C where
  δₗ := colineator a
  δₗ_naturality_left {X Y} f m := by
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← Category.assoc, ← unit_natural, Category.assoc, unit_colineator,
      unit_colineator_assoc, ← μₗ_naturality_left]
    rw [action_exchange_assoc]
  δₗ_naturality_right X {m m'} f := by
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← Category.assoc, ← unit_natural, Category.assoc, unit_colineator,
      unit_colineator_assoc, ← μₗ_naturality_right,
      ← Category.assoc, ← actionHomRight_comp, unit_natural a f, actionHomRight_comp, Category.assoc]
  δₗ_associativity X Y m := by
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← Category.assoc, unit_colineator, Category.assoc, μₗ_associativity,
      ← Category.assoc (a.unit.app _), ← unit_natural, Category.assoc,
      ← Category.assoc (a.unit.app _), unit_colineator, Category.assoc,
      ← μₗ_naturality_right, ← Category.assoc (X ⊴ₗ _), ← actionHomRight_comp,
      unit_colineator, actionHomRight_comp]
    simp
  δₗ_unitality_inv m := by
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    erw [← Category.assoc, ← unit_natural, Category.assoc, unit_colineator,
      ← Category.assoc, actionUnitIso_inv_naturality, Category.assoc, μₗ_unitality_inv G]

/-- In a left-rigid action, the mate equips the left adjoint with a strong lineator. -/
@[instance_reducible] def leftAdjointLinear [LeftRigidCategory C] : F.LeftLinear C := by
  letI := leftAdjointOplax (C := C) a
  exact ModuleColineator.strong F

end Left

variable [G.LaxLeftLinear C]

/-- The unit and counit squares for a pair of lineators correspond across `F ⊣ G`. -/
theorem mate_iff (X : C) :
    (∀ m, a.unit.app (X ⊙ₗ m) ≫ G.map (δₗ F X m) = X ⊴ₗ a.unit.app m ≫ μₗ G X (F.obj m)) ↔
    (∀ n, F.map (μₗ G X n) ≫ a.counit.app (X ⊙ₗ n) = δₗ F X (G.obj n) ≫ X ⊴ₗ a.counit.app n) := by
  constructor
  · intro unit n
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← Category.assoc, ← unit_natural, Category.assoc, a.right_triangle_components, Category.comp_id,
      reassoc_of% (unit (G.obj n)), ← μₗ_naturality_right, ← Category.assoc, ← actionHomRight_comp,
      a.right_triangle_components, actionHomRight_id, Category.id_comp]
    rfl
  · intro counit m
    apply (a.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    erw [counit_natural a, ← Category.assoc, a.left_triangle_components, Category.id_comp,
      counit, δₗ_naturality_right_assoc, ← actionHomRight_comp, a.left_triangle_components,
      actionHomRight_id, Category.comp_id]
    rfl

section ModuleMaps
variable {P : ModuleFunctor C M N} {Q : ModuleFunctor C N M}
  (b : P.toFunctor ⊣ Q.toFunctor)
  (mate : ∀ (X : C) (n : N), P.toFunctor.map (μₗ Q.toFunctor X n) ≫ b.counit.app (X ⊙ₗ n) =
    δₗ P.toFunctor X (Q.toFunctor.obj n) ≫ X ⊴ₗ b.counit.app n)

/-- The unit `Id_M → G F` is a module natural transformation for mate lineators. -/
def moduleUnit : ModuleFunctor.id C M ⟶ P.comp Q where
  hom := b.unit
  comm X m := by
    change 𝟙 _ ≫ b.unit.app (X ⊙ₗ m) = X ⊴ₗ b.unit.app m ≫ μₗ Q.toFunctor X _ ≫ Q.toFunctor.map (μₗ P.toFunctor X m)
    erw [Category.id_comp, ← Category.assoc, ← (mate_iff b X).mpr (mate X) m, Category.assoc,
      ← Q.toFunctor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, Q.toFunctor.map_id, Category.comp_id]

/-- The counit `F G → Id_N` is a module natural transformation for mate lineators. -/
def moduleCounit : Q.comp P ⟶ ModuleFunctor.id C N where
  hom := b.counit
  comm X n := by
    change (μₗ P.toFunctor X _ ≫ P.toFunctor.map (μₗ Q.toFunctor X n)) ≫ b.counit.app (X ⊙ₗ n) =
      X ⊴ₗ b.counit.app n ≫ 𝟙 _
    rw [Category.assoc, mate, Functor.LeftLinear.μₗ_comp_δₗ_assoc, Category.comp_id]

end ModuleMaps

end CatLib.ModuleAdjunction
