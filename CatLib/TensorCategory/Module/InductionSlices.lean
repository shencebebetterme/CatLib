/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:27:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.SubcategoryAction
public import CatLib.TensorCategory.Module.LeftSlices
public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # The outer action on induction along a tensor subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] left right
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    (D : ObjectProperty C) [D.IsMonoidal]

/-- The regular bimodule with restricted right action. -/
instance regular : BimoduleCategory C D.FullSubcategory C where
  translation Y := BimoduleCategory.regular.translation Y.obj
  naturality g X m := BimoduleCategory.regular.naturality g.hom X m
  tensor X m Y Z := BimoduleCategory.regular.tensor X m Y.obj Z.obj
  unit X m := BimoduleCategory.regular.unit X m

variable [Abelian C] (N : ObjectProperty M)
    (closed : ∀ (X : D.FullSubcategory) (n : M), N n → N (X.obj ⊙ₗ n))
local notation "B" => balanced D N closed

/-- For fixed `n`, the action `X ↦ X ⊙ n` is a left module functor. -/
@[instance_reducible] def inductionSlice (n : N.FullSubcategory) :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    ((B).first n).LeftLinear C := by
  letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
  let F := (B).first n
  let G := (actionRightModuleFunctor (C := C) n.obj).toFunctor
  have eq {m p : C} (f : m ⟶ p) : F.map f = f ⊵ₗ n.obj := actionHom_id f n.obj
  letI : F.LaxLeftLinear C := {
    μₗ A m := (αₗ A m n.obj).inv
    μₗ_naturality_left := by
      intro A A' f m
      rw [eq]
      exact μₗ_naturality_left G f m
    μₗ_naturality_right := by
      intro A m p f
      rw [eq, eq]
      exact μₗ_naturality_right G A f
    μₗ_associativity := by
      intro A A' m
      rw [eq]
      exact μₗ_associativity G A A' m
    μₗ_unitality := by
      intro m
      rw [eq]
      exact μₗ_unitality G m }
  letI (A m : C) : IsIso (μₗ F A m) := (αₗ A m n.obj).isIso_inv
  exact ModuleInternalHom.leftLinearOfIsIso F

/-- The induced product preserves left multiplication, including coherence
with its middle balancing. -/
def inductionSlices :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    (B).LeftSlices C := by
  letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
  refine { leftLinear := inductionSlice D N closed, left_naturality := ?_, balance_left := ?_ }
  · intro A m n q g
    change A ⊴ₗ (𝟙 m ⊙ₗₘ g.hom) ≫ (αₗ _ _ _).inv =
      (αₗ _ _ _).inv ≫ (𝟙 (A ⊗ m) ⊙ₗₘ g.hom)
    simp
  · intro A m d n
    change (αₗ A (m ⊗ d.obj) n.obj).inv ≫ ((α_ _ _ _).inv ⊙ₗₘ 𝟙 n.obj) ≫
      (αₗ (A ⊗ m) d.obj n.obj).hom = A ⊴ₗ (αₗ m d.obj n.obj).hom ≫ (αₗ A m (d.obj ⊙ₗ n.obj)).inv
    rw [actionHom_id]
    apply (cancel_epi (αₗ A (m ⊗ d.obj) n.obj).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_mono (αₗ A m (d.obj ⊙ₗ n.obj)).hom).mp
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi ((α_ A m d.obj).hom ⊵ₗ n.obj)).mp
    rw [hom_inv_actionHomLeft_assoc, associator_actionHom]

end CatLib.SubcategoryAction
