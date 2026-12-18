/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:11:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliComparison
public import CatLib.TensorCategory.ExactSequence.Central.Braided

/-! # Projection formulas descend to the Kleisli adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.KleisliComparison
open CategoryTheory Category Kleisli.Adjunction
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
local notation "T" => a.toMonad
local notation "L" => toKleisli (T)
local notation "U" => fromKleisli (T)
local notation "K" => comparison a
local notation "b" => adj (T)

theorem transpose {X : C} {Y : Kleisli (T)} (f : (L).obj X ⟶ Y) :
    (b).homEquiv _ _ f = a.homEquiv _ _ ((K).map f) := by
  unfold adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  exact ((a.homEquiv _ _).apply_symm_apply f.of).symm

theorem counit (X : Kleisli (T)) :
    (K).map ((b).counit.app X) = a.counit.app ((K).obj X) := by
  apply (a.homEquiv (R.obj ((K).obj X)) ((K).obj X)).injective
  have e := transpose a (X := (U).obj X) (Y := X) ((b).counit.app X)
  refine e.symm.trans ?_
  rw [← (b).homEquiv_symm_id, ← a.homEquiv_symm_id, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal TensorFunctor
variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]
attribute [local instance] monoidal strong freeStrong

theorem projLeft_eq (X : C) (V : Kleisli (T)) :
    projLeft (b) X V = projLeft a X ((K).obj V) ≫ R.map (μ F X V.of) := by
  rw [projLeft, transpose, projLeft, ← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv _ _)
  have d : δ (L) X ((U).obj V) = 𝟙 _ := by
    apply (cancel_epi (μ (L) X ((U).obj V))).mp
    rw [μ_δ, comp_id]
    rfl
  rw [d,id_comp,map_whiskerLeft,counit,assoc]
  rfl

theorem projRight_eq (V : Kleisli (T)) (X : C) :
    projRight (b) V X = projRight a ((K).obj V) X ≫ R.map (μ F V.of X) := by
  rw [projRight, transpose, projRight, ← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv _ _)
  have d : δ (L) ((U).obj V) X = 𝟙 _ := by
    apply (cancel_epi (μ (L) ((U).obj V) X)).mp
    rw [μ_δ, comp_id]
    rfl
  rw [d,id_comp,map_whiskerRight,counit,assoc]
  rfl

theorem projection [ProjectionFormula a] : ProjectionFormula (b) where
  left X V := by rw [projLeft_eq]; infer_instance
  right V X := by rw [projRight_eq]; infer_instance

theorem free_monoidal : (freeIso a).hom.IsMonoidal where
  unit := by
    change (ε F ≫ (K).map (𝟙 _)) ≫ 𝟙 _ = ε F
    rw [(K).map_id]
    simp
    erw [comp_id]
  tensor X Y := by
    change (μ F X Y ≫ (K).map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F X Y
    rw [(K).map_id]
    simp
    erw [comp_id]

theorem forget_monoidal :
    letI := a.rightAdjointLaxMonoidal
    letI := (b).rightAdjointLaxMonoidal
    (forgetIso a).hom.IsMonoidal := by
  let := a.rightAdjointLaxMonoidal
  let := (b).rightAdjointLaxMonoidal
  constructor
  · change (ε R ≫ R.map (ε F)) ≫ 𝟙 _ = (b).homEquiv _ _ (η (L))
    have d : η (L) = 𝟙 _ := by
      apply (cancel_epi (ε (L))).mp
      rw [ε_η, comp_id]
      rfl
    rw [transpose,d,(K).map_id]
    change (a.homEquiv _ _ (η F) ≫ R.map (ε F)) ≫ 𝟙 _ = a.homEquiv _ _ (𝟙 _)
    rw [comp_id, ← a.homEquiv_naturality_right, η_ε]
  · intro X Y
    change (productMap a ((K).obj X) ((K).obj Y) ≫ R.map (μ F X.of Y.of)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (b).homEquiv _ _
        (δ (L) _ _ ≫ ((b).counit.app X ⊗ₘ (b).counit.app Y))
    have d : δ (L) ((U).obj X) ((U).obj Y) = 𝟙 _ := by
      apply (cancel_epi (μ (L) ((U).obj X) ((U).obj Y))).mp
      rw [μ_δ, comp_id]
      rfl
    rw [comp_id, id_tensorHom_id, id_comp, transpose, d, id_comp, map_tensor, counit, counit]
    change a.homEquiv _ _ (δ F _ _ ≫ (a.counit.app _ ⊗ₘ a.counit.app _)) ≫ _ = _
    rw [← a.homEquiv_naturality_right, assoc]
    rfl

/-- Theorem 5.15 also gives a braided equivalence of the centers. -/
theorem centers [F.EssSurj] : ∃ G : Center (Kleisli (T)) ⥤ Center D,
    G.IsEquivalence ∧ Nonempty G.Braided :=
  ⟨FusionCenter.mapEquivalence (K), inferInstance, ⟨inferInstance⟩⟩

end CatLib.KleisliComparison
