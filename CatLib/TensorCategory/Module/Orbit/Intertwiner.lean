/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:40:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.TensorCategory.Module.ActionDualAdjunction

/-! # Propagating a component along a module orbit -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C]
    {m n l : M}

/-- The only possible component on a translate. -/
def translated (X : C) (t : F.obj m ⟶ G.obj m) :
    F.obj (X ⊙ₗ m) ⟶ G.obj (X ⊙ₗ m) :=
  δₗ F X m ≫ X ⊴ₗ t ≫ μₗ G X m

@[reassoc (attr := simp)]
theorem translated_μ (X : C) (t : F.obj m ⟶ G.obj m) :
    μₗ F X m ≫ translated X t = X ⊴ₗ t ≫ μₗ G X m := by
  simp [translated]

def Square (f : m ⟶ n) (t : F.obj m ⟶ G.obj m) (s : F.obj n ⟶ G.obj n) : Prop :=
  F.map f ≫ s = t ≫ G.map f

namespace Square
variable {t : F.obj m ⟶ G.obj m} {s : F.obj n ⟶ G.obj n} {r : F.obj l ⟶ G.obj l}
    {f : m ⟶ n} {g : n ⟶ l}

theorem comp (hf : Square f t s) (hg : Square g s r) : Square (f ≫ g) t r := by
  unfold Square at *
  rw [map_comp,map_comp,Category.assoc,hg,← Category.assoc,hf,Category.assoc]

theorem inverse {i : m ≅ n} (h : Square i.hom t s) : Square i.inv s t := by
  unfold Square at *
  rw [← F.mapIso_inv,← G.mapIso_inv,Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
  exact h.symm

theorem act (X : C) (hf : Square f t s) :
    Square (X ⊴ₗ f) (translated X t) (translated X s) := by
  unfold Square at *
  apply (cancel_epi (μₗ F X m)).mp
  rw [← Category.assoc,← μₗ_naturality_right,Category.assoc,translated_μ,
    translated_μ_assoc,← μₗ_naturality_right,← actionHomRight_comp_assoc,hf,actionHomRight_comp,
    Category.assoc]

theorem left {X Y : C} (a : X ⟶ Y) (t : F.obj m ⟶ G.obj m) :
    Square (a ⊵ₗ m) (translated X t) (translated Y t) := by
  unfold Square
  apply (cancel_epi (μₗ F X m)).mp
  rw [← Category.assoc,← μₗ_naturality_left,Category.assoc,translated_μ,
    translated_μ_assoc,← μₗ_naturality_left,action_exchange_assoc]

theorem unit (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [F.LeftLinear C] [G.LeftLinear C]
    (t : F.obj m ⟶ G.obj m) :
    Square (λₗ[C] m).hom (translated (𝟙_ C) t) t := by
  unfold Square
  apply (cancel_epi (μₗ F (𝟙_ C) m)).mp
  rw [translated_μ_assoc,← μₗ_unitality,← Category.assoc,← μₗ_unitality,
    actionUnitIso_hom_naturality]

theorem assoc (X Y : C) (t : F.obj m ⟶ G.obj m) :
    Square (αₗ X Y m).hom (translated (X ⊗ Y) t) (translated X (translated Y t)) := by
  unfold Square
  apply (cancel_epi (μₗ F (X ⊗ Y) m)).mp
  rw [translated_μ_assoc,μₗ_associativity,← Category.assoc,μₗ_associativity]
  simp only [Category.assoc,translated_μ,← actionHomRight_comp_assoc,
    tensor_actionHomRight_assoc,Iso.inv_hom_id_assoc]

end Square

/-- Compatibility with the arrows returning to the chosen object. -/
def Returns (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [F.LeftLinear C] [G.LeftLinear C]
    (t : F.obj m ⟶ G.obj m) : Prop :=
  ∀ (X : C) (a : X ⊙ₗ m ⟶ m), Square a (translated X t) t

/-- Rigidity turns an arbitrary map between translates into a return map. -/
theorem Returns.naturality [RightRigidCategory C] {t : F.obj m ⟶ G.obj m}
    (h : Returns C t) {X Y : C} (f : X ⊙ₗ m ⟶ Y ⊙ₗ m) :
    Square f (translated X t) (translated Y t) := by
  obtain ⟨g,rfl⟩ := ((actionDualAdjunction M Y (Yᘁ)).homEquiv (X ⊙ₗ m) m).surjective f
  have a := (Square.assoc (Yᘁ : C) X t).inverse.comp (h _ ((αₗ (Yᘁ : C) X m).hom ≫ g))
  rw [Iso.inv_hom_id_assoc] at a
  exact ((Square.unit C (translated X t)).inverse.comp
    ((Square.left (η_ Y (Yᘁ : C)) (translated X t)).comp
      (Square.assoc Y (Yᘁ : C) (translated X t)))).comp (a.act Y)

end CatLib.ModuleFunctor
