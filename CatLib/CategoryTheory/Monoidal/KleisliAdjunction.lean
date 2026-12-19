/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:35:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliTensor

/-! # The Kleisli adjunction of a monoidal monad -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalKleisli
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Kleisli.Adjunction
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable (T : Monad C) [IsMonoidalMonad T]
local notation "L" => toKleisli T
local notation "R" => fromKleisli T
attribute [local instance] monoidal

/-- The free functor is strict on the chosen tensor products. -/
def freeCore : (L).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by
    rw [Iso.refl_hom,Iso.refl_hom,id_comp,comp_id]
    exact pure_right f ((L).obj Y)
  μIso_hom_natural_right X f := by
    rw [Iso.refl_hom,Iso.refl_hom,id_comp,comp_id]
    exact pure_left ((L).obj X) f
  associativity X Y Z := by
    simp only [Iso.refl_hom,id_whiskerRight,whiskerLeft_id,comp_id,id_comp]
    rfl
  left_unitality X := by
    simp only [Iso.refl_hom,id_whiskerRight,id_comp]
    rfl
  right_unitality X := by
    simp only [Iso.refl_hom,whiskerLeft_id,id_comp]
    rfl

@[instance_reducible, local instance] def free : (L).Monoidal :=
  (freeCore T).toMonoidal

@[instance_reducible, local instance] def forget : (R).LaxMonoidal :=
  (adj T).rightAdjointLaxMonoidal

/-- Flake–Laugwitz–Posur, Theorem 5.9. -/
theorem adjunction : (adj T).IsMonoidal := by
  let := (adj T).rightAdjointLaxMonoidal
  infer_instance

theorem forget_one : ε (R) = ε T.toFunctor := by
  change (adj T).homEquiv _ _ (Functor.OplaxMonoidal.η (L)) = _
  have h : Functor.OplaxMonoidal.η (L) = 𝟙 _ := rfl
  rw [h]
  unfold adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  exact IsMonoidalMonad.one (T := T)

theorem forget_tensor (X Y : Kleisli T) :
    μ (R) X Y = μ T.toFunctor X.of Y.of := by
  change (adj T).homEquiv _ _ (𝟙 _ ≫ ((adj T).counit.app X ⊗ₘ (adj T).counit.app Y)) = _
  rw [id_comp]
  unfold adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (𝟙 (T.obj X.of) ⊗ₘ 𝟙 (T.obj Y.of)) ≫ μ T.toFunctor X.of Y.of = _
  rw [id_tensorHom_id,id_comp]

theorem recovery : (toKleisliCompFromKleisliIsoSelf T).hom.IsMonoidal where
  unit := by
    change (ε (R) ≫ (R).map (𝟙 _)) ≫ 𝟙 _ = ε T.toFunctor
    rw [(R).map_id,comp_id,comp_id,forget_one]
  tensor X Y := by
    change (μ (R) ((L).obj X) ((L).obj Y) ≫ (R).map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ T.toFunctor X Y
    rw [(R).map_id,comp_id,comp_id,id_tensorHom_id,id_comp,forget_tensor]
    rfl

end CatLib.MonoidalKleisli
