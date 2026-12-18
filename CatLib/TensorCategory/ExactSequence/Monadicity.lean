/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:25:04 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.RightAdjoint
public import CatLib.TensorCategory.ExactSequence.Algebras
public import CatLib.CategoryTheory.Abelian.TensorCoefficient
public import Mathlib.CategoryTheory.Monad.Monadicity

/-! # Linear monadic comparison for exact tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open Bimonad
namespace TensorFunctor

universe v
section
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {L : D ⥤ C} (a : L ⊣ F)

omit [Abelian D] in
/-- Beck comparison for a faithful right adjoint preserving finite colimits. -/
theorem monadic [F.Faithful] [PreservesFiniteColimits F] : (Monad.comparison a).IsEquivalence := by
  let : F.ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := F.mono_of_mono_map inferInstance
    have : Epi f := F.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  let : Monad.PreservesColimitOfIsReflexivePair F := ⟨fun _ _ => inferInstance⟩
  exact (Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms a).eqv

theorem additiveMonad [F.Additive] : a.toMonad.toFunctor.Additive := by
  let := a.isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let := L.additive_of_preservesBinaryBiproducts
  exact inferInstanceAs (L ⋙ F).Additive

variable (k : Type*) [Field k] [Linear k C] [Linear k D] [F.Linear k]

theorem linearMonad : a.toMonad.toFunctor.Linear k := by
  let := linear_of_right_adjoint k a
  exact inferInstanceAs ((L ⋙ F).Linear k)

theorem linearComparison [a.toMonad.toFunctor.Additive] [a.toMonad.toFunctor.Linear k] :
    (Monad.comparison a).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext (F.map_smul r f)

end

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C} (a : L ⊣ F) [L.OplaxMonoidal] [a.IsMonoidal]

theorem comparisonOver : (Monad.comparisonForget a).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ Functor.LaxMonoidal.ε F) ≫ 𝟙 _ = _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ Functor.LaxMonoidal.μ F X Y) ≫ 𝟙 _ =
      (𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ≫ Functor.LaxMonoidal.μ F X Y
    simp

end
end TensorFunctor

namespace TensorExactSequence

variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian D] [MonoidalCategory D] {i : B ⥤ C} {F : C ⥤ D}

/-- Equivalences of the middle term over the target carry the kernel
presentation along with them. -/
theorem transport (s : TensorExactSequence i F) (G : C ⥤ E) [G.IsEquivalence] (U : E ⥤ D)
    (e : G ⋙ U ≅ F) (n : IsNormalTensorFunctor U) : TensorExactSequence (i ⋙ G) U where
  full := by let := s.full; infer_instance
  faithful := by let := s.faithful; infer_instance
  normal := n
  dominant Y := by
    obtain ⟨X,j,h⟩ := s.dominant Y
    exact ⟨G.obj X, j ≫ (e.app X).inv,inferInstance⟩
  kernel Z := by
    constructor
    · rintro ⟨X,⟨t⟩⟩
      exact (s.trivial X).iso ((e.app (i.obj X)).symm ≪≫ U.mapIso t)
    · intro h
      let X := G.objPreimage Z
      let t := G.objObjPreimageIso Z
      have x : tensorKernel F X := IsSumOfTensorUnits.iso h ((U.mapIso t).symm ≪≫ e.app X)
      obtain ⟨A,⟨u⟩⟩ := (s.kernel X).mpr x
      exact ⟨A,⟨G.mapIso u ≪≫ t⟩⟩

end TensorExactSequence
end CatLib
