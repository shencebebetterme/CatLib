/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:46:07 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionComparison
public import CatLib.TensorCategory.Module.BraidedInduction

/-! # The braided boundary of an invertible module category -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter
open scoped MonoidalLeftAction
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ X : C, (actionLeft M X).Additive] [∀ m : M, (actionRight C m).Linear k]
    [∀ m : M, (actionRight C m).Additive]
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local notation "I" => positiveInduction k C M
local notation "N" => reverseBraided (A := C) ⋙ (J) ⋙ Center.forget (D)

/-- Both inductions here have source C with its original tensor product.
Equation (23) determines a braided autoequivalence up to monoidal isomorphism. -/
theorem induction_boundary (a : (I).IsEquivalence) (b : (N).IsEquivalence) :
    ∃ T : LinearBraidedEquivalence k C C,
      ∀ S : LinearBraidedEquivalence k C C, MonoidallyIsomorphic (I) (S.equiv.functor ⋙ N) ↔
        BraidedAutEquivClass.of S = BraidedAutEquivClass.of T := by
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (reverseBraided (A := C)).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (reverseBraided (A := C)).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C ⋙ (J) ⋙ Center.forget (D)).IsEquivalence := a
  have rev : ∀ Z W, Functor.LaxMonoidal.μ (J) Z W ≫ (J).map (β_ Z W).hom =
      (β_ ((J).obj W) ((J).obj Z)).inv ≫ Functor.LaxMonoidal.μ (J) W Z := by
    let := reverseBraiding (Center (D))
    let := centerActionBraided k C M
    exact Functor.LaxBraided.braided (F := J)
  obtain ⟨T,m⟩ := InductionComparison.exists_boundary (J) rev k
  refine ⟨T,fun S => ?_⟩
  rw [BraidedAutEquivClass.of_eq_iff]
  change _ ↔ MonoidallyIsomorphic S.equiv.functor T.equiv.functor
  exact ⟨fun h => MonoidallyIsomorphic.cancel (N) (h.symm.trans m),
    fun h => m.trans (h.symm.whiskerRight (N))⟩

end CatLib.DualModuleCategory
