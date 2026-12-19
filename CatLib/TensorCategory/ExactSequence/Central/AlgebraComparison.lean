/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:55:23 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.MonoidalAlgebras

/-! # The lax monoidal comparison to the category of algebras -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
set_option backward.isDefEq.respectTransparency false

theorem comparison_bilin (X Y : D) :
    Bilin ((K).obj X) ((K).obj Y) ((K).obj (X ⊗ Y)) (μ R X Y) := by
  change (R.map (a.counit.app X) ⊗ₘ R.map (a.counit.app Y)) ≫ μ R X Y =
    μ (F ⋙ R) (R.obj X) (R.obj Y) ≫ R.map (F.map (μ R X Y)) ≫ R.map (a.counit.app (X ⊗ Y))
  erw [μ_natural R (a.counit.app X) (a.counit.app Y),comp_μ,assoc,← R.map_comp,Adjunction.map_μ_comp_counit_app_tensor,
    ← R.map_comp,Functor.Monoidal.μ_δ_assoc]
  rfl

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C] [InvertibleStrength a.toMonad]
attribute [local instance] exact_monad monoidal free forget adjunction

def comparisonUnit : (T).free.obj (𝟙_ C) ⟶ (K).obj (𝟙_ D) :=
  extend _ (ε R)

def comparisonTensor (X Y : D) : prod ((K).obj X) ((K).obj Y) ⟶ (K).obj (X ⊗ Y) :=
  desc (comparison_bilin a X Y)

@[instance_reducible, local instance] def comparison : (K).LaxMonoidal := by
  let : ((K) ⋙ (T).forget).LaxMonoidal := (inferInstance : R.LaxMonoidal)
  exact laxMonoidalOfComposite (K) (T).forget (comparisonUnit a) (comparisonTensor a)
    (gen ((K).obj _) (ε R)) (fun X Y => fac (comparison_bilin a X Y))

@[reassoc] theorem comparison_one :
    (T).η.app (𝟙_ C) ≫ (ε (K)).f = ε R :=
  gen ((K).obj _) (ε R)

@[reassoc] theorem comparison_tensor (X Y : D) :
    q ((K).obj X) ((K).obj Y) ≫ (μ (K) X Y).f = μ R X Y :=
  fac (comparison_bilin a X Y)

theorem forget_square : (Monad.comparisonForget a).hom.IsMonoidal where
  unit := by
    change (_ ≫ (ε (K)).f) ≫ 𝟙 _ = ε R
    rw [comp_id]
    exact comparison_one a
  tensor X Y := by
    change (_ ≫ (μ (K) X Y).f) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ R X Y
    rw [comp_id,id_tensorHom_id,id_comp]
    exact comparison_tensor a X Y

theorem unit_square : ε (K) ≫ (K).map (ε F) = ε (T).free := by
  apply free_ext
  erw [Monad.Algebra.comp_f,comparison_one_assoc,free_unit,Monad.Algebra.id_f,comp_id]
  exact (@IsMonoidalMonad.one C _ _ a.toMonad (MonoidalKleisli.ofAdjunction a)).symm

theorem tensor_square (X Y : C) :
    μ (K) (F.obj X) (F.obj Y) ≫ (K).map (μ F X Y) = μ (T).free X Y := by
  apply hom_ext
  erw [Monad.Algebra.comp_f,comparison_tensor_assoc,free_tensor,freeIso_eq]
  exact (comp_μ F R X Y).symm

theorem free_square : (eqToIso (Monad.left_comparison a)).hom.IsMonoidal where
  unit := by
    rw [comp_ε,unit_square]
    exact comp_id _
  tensor X Y := by
    rw [comp_μ,tensor_square]
    change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    erw [comp_id,id_tensorHom_id,id_comp]


/-- Compatibility with the forgetful triangle already forces the lax structure. -/
theorem comparison_unique [m : (K).LaxMonoidal]
    (h : (Monad.comparisonForget a).hom.IsMonoidal) : m = comparison a := by
  apply Functor.LaxMonoidal.ext
  · apply free_ext
    refine Eq.trans ?_ (comparison_one a).symm
    have w := h.unit
    change ((T).η.app (𝟙_ C) ≫ (ε (K)).f) ≫ 𝟙 _ = ε R at w
    erw [comp_id] at w
    exact w
  · funext X Y
    apply hom_ext
    refine Eq.trans ?_ (comparison_tensor a X Y).symm
    have w := h.tensor X Y
    change (q ((K).obj X) ((K).obj Y) ≫ (μ (K) X Y).f) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ R X Y at w
    erw [comp_id,id_tensorHom_id,id_comp] at w
    exact w

omit [HasReflexiveCoequalizers C] [Polyad.TensorExact C] [InvertibleStrength a.toMonad]
  [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal] in
theorem transpose {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    (T).adj.homEquiv X ((K).obj Y) ((K).map f) = a.homEquiv X Y f := by
  rw [Adjunction.homEquiv_unit,Monad.adj_unit,Adjunction.homEquiv_unit]
  rfl

end CatLib.MonoidalEM
