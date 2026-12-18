/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:47:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.StabilizerComparison

/-! # Stabilizers arising from a decomposition of an algebra -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Stabilizer
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open MonObj
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    {H : Type*} [Group H] {X : M}

variable {A : C} [MonObj A] [ModObj A X]

/-- An algebra with invertible products on homogeneous summands
gives a coherent stabilizer on any module where the summands act invertibly. -/
def ofAlgebra (L : H → C) (j : ∀ a, L a ⟶ A)
    (mul : ∀ a b, ∃ e : L a ⊗ L b ≅ L (a*b), (j a ⊗ₘ j b) ≫ μ[A] = e.hom ≫ j (a*b))
    (iso : ∀ a, IsIso (j a ⊵ₗ X ≫ γ[A,X]))
    (faith : ∀ a, (actionLeft M (L a)).Faithful) : Stabilizer (C := C) H X where
  L := L
  e a := asIso (j a ⊵ₗ X ≫ γ[A,X])
  mul a b := (mul a b).choose
  faithful := faith
  comp a b := by
    change (mul a b).choose.hom ⊵ₗ X ≫ j (a*b) ⊵ₗ X ≫ γ[A,X] =
      (αₗ (L a) (L b) X).hom ≫ L a ⊴ₗ (j b ⊵ₗ X ≫ γ[A,X]) ≫ j a ⊵ₗ X ≫ γ[A,X]
    rw [← comp_actionHomLeft_assoc,← (mul a b).choose_spec,comp_actionHomLeft,assoc,ModObj.mul_smul]
    have naturality := actionAssocIso_hom_naturality (j a) (j b) (𝟙 X)
    simp only [actionHom_id] at naturality
    rw [← assoc,naturality,assoc,actionHom_def',assoc,← action_exchange_assoc,
      actionHomRight_comp,assoc]

variable (s : Stabilizer (C := C) H X) (j : ∀ a, s.L a ⟶ A)
    (e : ∀ a, (s.e a).hom = j a ⊵ₗ X ≫ γ[A,X])

include e in
theorem image_eq (F : ModuleFunctor C M M) (a : H) :
    (s.image F a).hom = j a ⊵ₗ F.toFunctor.obj X ≫ mapAction F.toFunctor A γ[A,X] := by
  change μₗ F.toFunctor (s.L a) X ≫ F.toFunctor.map (s.e a).hom = _
  rw [e,Functor.map_comp,mapAction,μₗ_naturality_left_assoc]

include e in
theorem commutes [Preadditive C] [Preadditive M] [Fintype H]
    [∀ Y : M, (actionRight C Y).Additive]
    (p : ∀ a, A ⟶ s.L a) (total : ∑ a, p a ≫ j a = 𝟙 A)
    {F G : ModuleFunctor C M M} {u : F.toFunctor.obj X ⟶ G.toFunctor.obj X}
    (h : ∀ a, (s.image F a).hom ≫ u = s.L a ⊴ₗ u ≫ (s.image G a).hom) :
    mapAction F.toFunctor A γ[A,X] ≫ u = A ⊴ₗ u ≫ mapAction G.toFunctor A γ[A,X] := by
  let T := actionRight C (F.toFunctor.obj X)
  have sum := congrArg T.map total
  rw [T.map_sum,T.map_id] at sum
  erw [← id_comp (mapAction F.toFunctor A γ[A,X] ≫ u),
    ← id_comp (A ⊴ₗ u ≫ mapAction G.toFunctor A γ[A,X]),← sum,
    Preadditive.sum_comp,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [T.map_comp,assoc,assoc]
  apply congrArg (T.map (p a) ≫ ·)
  change j a ⊵ₗ F.toFunctor.obj X ≫ _ = j a ⊵ₗ F.toFunctor.obj X ≫ _
  rw [← assoc,← s.image_eq j e,h,s.image_eq j e,action_exchange_assoc]

end CatLib.ModuleFunctor.Stabilizer
