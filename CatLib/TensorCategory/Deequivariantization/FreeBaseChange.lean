/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:55:54 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.EquivariantBaseChange
public import CatLib.TensorCategory.Deequivariantization.CentralFree

/-! # Base change of free modules

A central comparison `B ≅ F(A)` identifies `F(X) ⊗ B` with
`F(X ⊗ A)` as right `B`-modules. On the generators the comparison is
`F(η_X)`, which gives both monoidal compatibilities.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace BaseChange
variable {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D}
    [CentralMonObj A.X] [CentralMonObj B.X] (e : BaseChange F A B)

local notation "T" => rightModuleMonad A.X
local notation "S" => rightModuleMonad B.X

/-- On free modules, base change is computed by `1 ⊗ e` followed by `μ_F`. -/
def freeIso (X : C) : (S).free.obj (F.obj X) ≅ e.functor.obj ((T).free.obj X) :=
  Monad.Algebra.isoMk
    (whiskerLeftIso (F.obj X) ((Mon.forget D).mapIso e.algebra) ≪≫ μIso F X A.X) (by
    change (F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X) ▷ B.X ≫
        F.obj (X ⊗ A.X) ◁ e.algebra.hom.hom ≫ μ F (X ⊗ A.X) A.X ≫
          F.map ((α_ X A.X A.X).hom ≫ X ◁ MonObj.mul) =
      ((α_ (F.obj X) B.X B.X).hom ≫ F.obj X ◁ MonObj.mul) ≫ F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X
    rw [Category.assoc, ← whiskerLeft_comp_assoc, IsMonHom.mul_hom]
    change _ = _ ≫ F.obj X ◁ ((e.algebra.hom.hom ⊗ₘ e.algebra.hom.hom) ≫
      μ F A.X A.X ≫ F.map MonObj.mul) ≫ _
    erw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, F.map_comp,
      Functor.LaxMonoidal.associativity_assoc, associator_naturality_middle_assoc,
      associator_naturality_right_assoc, tensorHom_def', whiskerLeft_comp, whiskerLeft_comp,
      whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc, μ_natural_right])

/-- The comparison commutes with insertion of a free generator. -/
@[reassoc] theorem generator_freeIso (X : C) :
    (S).η.app (F.obj X) ≫ (e.freeIso X).hom.f = F.map ((T).η.app X) := by
  change ((ρ_ (F.obj X)).inv ≫ F.obj X ◁ MonObj.one (X := B.X)) ≫
      F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X = F.map ((ρ_ X).inv ≫ X ◁ MonObj.one)
  rw [Category.assoc, ← whiskerLeft_comp_assoc, IsMonHom.one_hom]
  change _ ≫ F.obj X ◁ (ε F ≫ F.map MonObj.one) ≫ _ = _
  rw [whiskerLeft_comp, Category.assoc, μ_natural_right, right_unitality_inv_assoc, F.map_comp]

/-- The comparison `F(X) ⊗ B ≅ F(X ⊗ A)` is natural in `X`. -/
def freeComparison : F ⋙ (S).free ≅ (T).free ⋙ e.functor :=
  NatIso.ofComponents e.freeIso (by
    intro X Y f
    apply Monad.Algebra.Hom.ext
    change F.map f ▷ B.X ≫ F.obj Y ◁ e.algebra.hom.hom ≫ μ F Y A.X =
      (F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X) ≫ F.map (f ▷ A.X)
    erw [← whisker_exchange_assoc, μ_natural_left, Category.assoc])

end BaseChange

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The inverse free tensorator takes a generator to the tensor of generators. -/
@[reassoc] theorem generator_free_δ (A : C) [MonObj A] [CentralMonObj A] (X Y : C) :
    (rightModuleMonad A).η.app (X ⊗ Y) ≫ (δ (rightModuleMonad A).free X Y).f =
      ((rightModuleMonad A).η.app X ⊗ₘ (rightModuleMonad A).η.app Y) ≫
        tensorQuotient ((rightModuleMonad A).free.obj X) ((rightModuleMonad A).free.obj Y) := by
  let T := rightModuleMonad A
  let := T.adj.leftAdjointOplaxMonoidal
  have e := (T.adj.homEquiv (X ⊗ Y) (T.free.obj X ⊗ T.free.obj Y)).apply_symm_apply
    ((T.adj.unit.app X ⊗ₘ T.adj.unit.app Y) ≫ μ T.forget _ _)
  have un (Z : C) : T.adj.unit.app Z = T.η.app Z := Category.comp_id _
  change T.η.app (X ⊗ Y) ≫ (δ T.free X Y).f = _
  conv_rhs => rw [← un, ← un, ← forget_tensorator]
  have gen (p : T.free.obj (X ⊗ Y) ⟶ T.free.obj X ⊗ T.free.obj Y) :
      T.adj.homEquiv _ _ p = T.η.app (X ⊗ Y) ≫ p.f := by
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  rw [← gen]
  exact e

/-- Multiplication of two free generators is a free generator for `X ⊗ Y`. -/
@[reassoc] theorem generator_free_μ (A : C) [MonObj A] [CentralMonObj A] (X Y : C) :
    ((rightModuleMonad A).η.app X ⊗ₘ (rightModuleMonad A).η.app Y) ≫
      tensorQuotient ((rightModuleMonad A).free.obj X) ((rightModuleMonad A).free.obj Y) ≫
        (μ (rightModuleMonad A).free X Y).f = (rightModuleMonad A).η.app (X ⊗ Y) := by
  rw [← Category.assoc, ← generator_free_δ, Category.assoc, ← Monad.Algebra.comp_f, δ_μ]
  exact Category.comp_id _

theorem free_ε_carrier (A : C) [MonObj A] [CentralMonObj A] :
    (ε (rightModuleMonad A).free).f = (λ_ A).inv := by
  apply (cancel_mono (λ_ A).hom).mp
  rw [Iso.inv_hom_id]
  have eq := congrArg Monad.Algebra.Hom.f (ε_η (rightModuleMonad A).free)
  rw [free_η] at eq
  exact eq

namespace BaseChange
variable {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D}
    [CentralMonObj A.X] [CentralMonObj B.X] (e : BaseChange F A B)
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

local notation "T" => rightModuleMonad A.X
local notation "S" => rightModuleMonad B.X

/-- Compatibility with free induction is monoidal. This can be verified
on the generators before passing to the relative tensor product. -/
instance freeComparison_monoidal : e.freeComparison.hom.IsMonoidal where
  unit := by
    apply Monad.Algebra.Hom.ext
    change ((ε (S).free).f ≫ ε F ▷ B.X) ≫ F.obj (𝟙_ C) ◁ e.algebra.hom.hom ≫ μ F _ _ =
      e.algebra.hom.hom ≫ F.map (ε (T).free).f
    erw [free_ε_carrier, free_ε_carrier, Category.assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, left_unitality_inv]
  tensor X Y := by
    apply (cancel_epi (δ (S).free (F.obj X) (F.obj Y))).mp
    change _ ≫ (μ (S).free (F.obj X) (F.obj Y) ≫ (S).free.map (μ F X Y)) ≫
        (e.freeIso (X ⊗ Y)).hom =
      _ ≫ ((e.freeIso X).hom ⊗ₘ (e.freeIso Y).hom) ≫
        μ e.functor ((T).free.obj X) ((T).free.obj Y) ≫ e.functor.map (μ (T).free X Y)
    rw [Category.assoc, δ_μ_assoc]
    apply ((S).adj.homEquiv _ _).injective
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
    change (S).η.app _ ≫ (S).map (μ F X Y) ≫ _ =
      _ ≫ _ ≫ _ ≫ _ ≫ F.map (μ (T).free X Y).f
    rw [← (S).η.naturality_assoc, generator_freeIso, generator_free_δ_assoc,
      tensorQuotient_natural_assoc, e.quotient_μ_assoc, ← Category.assoc,
      tensorHom_comp_tensorHom, generator_freeIso, generator_freeIso]
    erw [μ_natural_assoc, ← F.map_comp, ← F.map_comp, generator_free_μ]
    rfl

end BaseChange
end CatLib.CentralMonObj
