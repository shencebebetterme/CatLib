/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:40:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionFamily
public import Mathlib.CategoryTheory.Products.Unitor
public import CatLib.TensorCategory.Module.Basic

/-! # Module natural transformations out of an action probe

The parameter at the unit classifies all module transformations.

Adapted from quantum-topology R964 (4934c65),
`KongZheng.General.FreeModuleFunctor`, for CatLib's linear right exact functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v u
variable {k : Type*} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    {W : M ⥤ M} {hw : rightExactLinear k M M W}
    {m₀ : M} {e : actionRight C m₀ ⟶ actionRight C m₀ ⋙ W}

/-- The translates of a map into a module endofunctor. -/
def ModuleFunctor.translates (U : ModuleFunctor C M M) (u : m₀ ⟶ U.toFunctor.obj m₀) :
    actionRight C m₀ ⟶ actionRight C m₀ ⋙ U.toFunctor where
  app c := c ⊴ₗ u ≫ μₗ U.toFunctor c m₀
  naturality {X Y} f := by
    change f ⊵ₗ m₀ ≫ _ = _ ≫ U.toFunctor.map (f ⊵ₗ m₀)
    rw [← action_exchange_assoc, μₗ_naturality_left, Category.assoc]

theorem IsRightExactProbe.existsUnique_linear [W.LeftLinear C] {u₁ : m₀ ⟶ W.obj m₀}
    (h : IsRightExactProbe.{v,u} (actionRight C m₀) ⟨W,hw⟩ e)
    (hu₁ : ∀ c, e.app c = c ⊴ₗ u₁ ≫ μₗ W c m₀)
    (hM : ∀ c : C, rightExactLinear k M M (actionLeft M c))
    (F : M ⥤ M) [F.LeftLinear C] (hf : rightExactLinear k M M F) (t : m₀ ⟶ F.obj m₀) :
    ∃! η : W ⟶ F, IsModuleNatTrans C η ∧ u₁ ≫ η.app m₀ = t := by
  let I := Discrete (PUnit : Type)
  let X : I ⥤ M := (Functor.const I).obj m₀
  let π : C × I ⥤ C := prod.rightUnitor C
  let p : orbitFamily C X ≅ π ⋙ actionRight C m₀ :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
      change (f.1 ⊵ₗ m₀ ≫ y.1 ⊴ₗ 𝟙 m₀) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ⊵ₗ m₀
      simp)
  let s : X ⋙ 𝟭 M ⟶ X ⋙ F := ⟨fun _ => t, fun _ _ _ => by
    change 𝟙 _ ≫ t = t ≫ F.map (𝟙 _)
    simp⟩
  let hi : rightExactLinear k M M (𝟭 M) :=
    ⟨inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 M)), inferInstance⟩
  let : (𝟭 M).LeftLinear C := (ModuleFunctor.id C M).linear
  have eq (c : C) (i : I) : p.hom.app (c,i) ≫ e.app (π.obj (c,i)) =
      c ⊴ₗ u₁ ≫ μₗ W c m₀ ≫ W.map (p.hom.app (c,i)) := by
    change 𝟙 _ ≫ e.app c = _ ≫ _ ≫ W.map (𝟙 _)
    erw [W.map_id, Category.comp_id, Category.id_comp, hu₁]
  obtain ⟨η, ⟨l,v⟩, uniq⟩ :=
    h.linear_after_transfer (W := W) (u₀ := fun _ => u₁) π p eq hM hM hi hf s
  refine ⟨η, ⟨fun c m => ?_, v ⟨PUnit.unit⟩⟩, ?_⟩
  · change μₗ W c m ≫ η.app (c ⊙ₗ m) = c ⊴ₗ η.app m ≫ μₗ F c m
    have z : 𝟙 _ ≫ c ⊴ₗ η.app m =
        μₗ W c m ≫ η.app (c ⊙ₗ m) ≫ Functor.OplaxLeftLinear.δₗ F c m := l c m
    rw [Category.id_comp] at z
    rw [z, Category.assoc, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
  · intro θ hθ
    apply uniq
    refine ⟨fun c m => ?_, fun _ => hθ.2⟩
    change 𝟙 _ ≫ c ⊴ₗ θ.app m =
        μₗ W c m ≫ θ.app (c ⊙ₗ m) ≫ Functor.OplaxLeftLinear.δₗ F c m
    rw [Category.id_comp, ← Category.assoc, hθ.1, Category.assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]

end CatLib
