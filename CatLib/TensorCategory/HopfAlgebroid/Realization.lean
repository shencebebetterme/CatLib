/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:42:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Hopf
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # Linear realizations of rigid monoidal categories -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v

variable (k : Type*) [Field k] {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear k C] [Linear k B]
    [MonoidalCategory C] [MonoidalCategory B]

/-- Linear tensor equivalence with the modules over a Hopf monad admitting
a right adjoint. The base need not be rigid. -/
def Realization (C B : Type*) [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear k C] [Linear k B]
    [MonoidalCategory C] [MonoidalCategory B] : Prop :=
  ∃ (T : Monad B) (_ : IsBimonad T) (_ : T.toFunctor.Additive) (_ : T.toFunctor.Linear k),
    T.toFunctor.IsLeftAdjoint ∧ LeftFusionInvertible T ∧ RightFusionInvertible T ∧
      ∃ e : C ≌ T.Algebra, e.functor.Linear k ∧ Nonempty e.functor.Monoidal

variable {U : C ⥤ B} [U.Additive] [U.Linear k] [U.Monoidal]
    {F : B ⥤ C} (a : F ⊣ U) [F.Additive] [F.Linear k]

local instance monadAdditive : a.toMonad.toFunctor.Additive :=
  inferInstanceAs (F ⋙ U).Additive

local instance monadLinear : a.toMonad.toFunctor.Linear k :=
  inferInstanceAs ((F ⋙ U).Linear k)

instance comparison_additive : (Monad.comparison a).Additive where
  map_add {_ _} f g := Monad.Algebra.Hom.ext (U.map_add (f := f) (g := g))

instance comparison_linear : (Monad.comparison a).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext (U.map_smul r f)

variable [RigidCategory C]
include a in
theorem realize_adj [U.IsLeftAdjoint] {V : B ⥤ C} (e : 𝟭 C ≅ U ⋙ V) :
    Realization k C B := by
  let := a.leftAdjointOplaxMonoidal
  let := a.isLeftAdjoint
  let := Fibre.monadic a e
  exact ⟨a.toMonad,inferInstance,inferInstanceAs (F ⋙ U).Additive,
    inferInstanceAs ((F ⋙ U).Linear k),inferInstanceAs (F ⋙ U).IsLeftAdjoint,
    Fibre.left a,Fibre.right a,(Monad.comparison a).asEquivalence,
    inferInstanceAs ((Monad.comparison a).Linear k),⟨comparisonMonoidal a⟩⟩

theorem realize [U.IsLeftAdjoint] [U.IsRightAdjoint] {V : B ⥤ C} (e : 𝟭 C ≅ U ⋙ V) :
    Realization k C B := by
  let b := CategoryTheory.Adjunction.ofIsRightAdjoint U
  have : U.leftAdjoint.Additive := by
    constructor
    intro X Y f g
    apply (b.homEquiv _ _).injective
    simp only [CategoryTheory.Adjunction.homEquiv_unit,U.map_add,Preadditive.comp_add]
    rw [b.unit_naturality,b.unit_naturality,b.unit_naturality,Preadditive.add_comp]
  have : U.leftAdjoint.Linear k := by
    constructor
    intro X Y f r
    apply (b.homEquiv _ _).injective
    simp only [CategoryTheory.Adjunction.homEquiv_unit,U.map_smul,Linear.comp_smul]
    rw [b.unit_naturality,b.unit_naturality,Linear.smul_comp]
  exact realize_adj k b e

end CatLib.HopfAlgebroid
