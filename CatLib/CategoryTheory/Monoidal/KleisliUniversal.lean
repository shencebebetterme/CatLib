/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:36:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliAdjunction
public import CatLib.CategoryTheory.Monoidal.KleisliComparison

/-! # The universal comparison from the monoidal Kleisli category -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalKleisli
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Kleisli.Adjunction
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Build the structure directly from the two monoidal transformations. -/
@[instance_reducible] def ofCells (T : Monad C) [T.toFunctor.LaxMonoidal]
    [h : T.η.IsMonoidal] [p : T.μ.IsMonoidal] : IsMonoidalMonad T where
  one := by
    have e := h.unit
    change 𝟙 _ ≫ _ = _ at e
    rwa [id_comp] at e
  unit_tensor X Y := by
    have e := (h.tensor X Y).symm
    change _ = 𝟙 _ ≫ _ at e
    rwa [id_comp] at e
  mul_one := by simpa only [comp_ε,assoc] using p.unit
  mul_tensor X Y := by simpa only [comp_μ,assoc] using p.tensor X Y

variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]

theorem multiplication : NatTrans.IsMonoidal (F₁ := (F ⋙ R) ⋙ F ⋙ R) (F₂ := F ⋙ R)
    a.toMonad.μ := by
  let m := (Functor.associator (F ⋙ R) F R).inv ≫ Functor.whiskerRight
    ((Functor.associator F R F).hom ≫ Functor.whiskerLeft F a.counit ≫ F.rightUnitor.hom) R
  have h : a.toMonad.μ = m := by
    ext X
    change R.map (a.counit.app (F.obj X)) = 𝟙 _ ≫ R.map (𝟙 _ ≫ a.counit.app (F.obj X) ≫ 𝟙 _)
    rw [id_comp,id_comp,comp_id]
  rw [h]
  unfold m
  infer_instance

@[instance_reducible, local instance] def ofAdjunction : IsMonoidalMonad a.toMonad :=
  @ofCells C _ _ a.toMonad (inferInstanceAs (F ⋙ R).LaxMonoidal)
    (inferInstanceAs a.unit.IsMonoidal) (multiplication a)

local notation "T" => a.toMonad
local notation "K" => KleisliComparison.comparison a
attribute [local instance] monoidal free forget

/-- Transposition of a tensor of arrows is determined by the monoidal unit. -/
theorem transpose_tensor {W X Y Z : C} (f : F.obj W ⟶ F.obj X) (g : F.obj Y ⟶ F.obj Z) :
    a.homEquiv _ _ ((Functor.OplaxMonoidal.δ F W Y) ≫ (f ⊗ₘ g) ≫ μ F X Z) =
      ((a.homEquiv _ _ f) ⊗ₘ (a.homEquiv _ _ g)) ≫ μ (F ⋙ R) X Z := by
  simp only [Adjunction.homEquiv_unit,R.map_comp,comp_μ]
  rw [Adjunction.unit_app_tensor_comp_map_δ_assoc,
    ← μ_natural_assoc,tensorHom_comp_tensorHom_assoc]

theorem tensor {X Y Z W : Kleisli (T)} (f : X ⟶ Y) (g : Z ⟶ W) :
    (K).map (f ⊗ₘ g) =
      Functor.OplaxMonoidal.δ F X.of Z.of ≫ ((K).map f ⊗ₘ (K).map g) ≫ μ F Y.of W.of := by
  apply (a.homEquiv (X.of ⊗ Z.of) (F.obj (Y.of ⊗ W.of))).injective
  rw [transpose_tensor]
  change a.homEquiv _ _ ((a.homEquiv _ _).symm _) =
    (a.homEquiv _ _ ((a.homEquiv _ _).symm f.of) ⊗ₘ
      a.homEquiv _ _ ((a.homEquiv _ _).symm g.of)) ≫ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

open Functor.Monoidal KleisliComparison

theorem tensor_square {X Y Z W : Kleisli (T)} (f : X ⟶ Y) (g : Z ⟶ W) :
    ((K).map f ⊗ₘ (K).map g) ≫ μ F Y.of W.of =
      μ F X.of Z.of ≫ (K).map (f ⊗ₘ g) := by
  rw [tensor,μ_δ_assoc]

/-- The canonical comparison, now with the tensor structure built
directly from the monad, has the same constraints as the left adjoint. -/
def comparisonCore : (K).CoreMonoidal where
  εIso := εIso F
  μIso X Y := μIso F X.of Y.of
  μIso_hom_natural_left f Z := by
    simpa only [(K).map_id,tensorHom_id] using! tensor_square a f (𝟙 Z)
  μIso_hom_natural_right Z f := by
    simpa only [(K).map_id,id_tensorHom] using! tensor_square a (𝟙 Z) f
  associativity X Y Z := by
    change μ F X.of Y.of ▷ F.obj Z.of ≫ μ F (X.of ⊗ Y.of) Z.of ≫
      (K).map ((toKleisli (T)).map (α_ X.of Y.of Z.of).hom) = _
    rw [free_map]
    exact Functor.LaxMonoidal.associativity F X.of Y.of Z.of
  left_unitality X := by
    change _ = ε F ▷ F.obj X.of ≫ μ F (𝟙_ C) X.of ≫
      (K).map ((toKleisli (T)).map (λ_ X.of).hom)
    rw [free_map]
    exact Functor.LaxMonoidal.left_unitality F _
  right_unitality X := by
    change _ = F.obj X.of ◁ ε F ≫ μ F X.of (𝟙_ C) ≫
      (K).map ((toKleisli (T)).map (ρ_ X.of).hom)
    rw [free_map]
    exact Functor.LaxMonoidal.right_unitality F _

@[instance_reducible, local instance] def strongComparison : (K).Monoidal :=
  (comparisonCore a).toMonoidal

theorem free_square : (freeIso a).hom.IsMonoidal where
  unit := by
    change (ε F ≫ (K).map (𝟙 _)) ≫ 𝟙 _ = ε F
    erw [(K).map_id,comp_id,comp_id]
  tensor X Y := by
    change (μ F X Y ≫ (K).map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F X Y
    erw [(K).map_id,comp_id,comp_id,id_tensorHom_id,id_comp]

theorem forget_square : (forgetIso a).hom.IsMonoidal where
  unit := by
    change (ε R ≫ R.map (ε F)) ≫ 𝟙 _ = ε (fromKleisli (T))
    rw [comp_id,forget_one]
    rfl
  tensor X Y := by
    change (μ R (F.obj X.of) (F.obj Y.of) ≫ R.map (μ F X.of Y.of)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (fromKleisli (T)) X Y
    rw [comp_id,id_tensorHom_id,id_comp,forget_tensor]
    rfl

end CatLib.MonoidalKleisli
