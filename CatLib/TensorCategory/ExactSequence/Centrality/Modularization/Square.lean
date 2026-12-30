/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:35:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterForget
public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Kernel
public import CatLib.TensorCategory.ExactSequence.Centrality.OverTarget

/-! # The forgetful square for a group action on a center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal MonoidallyIsomorphic
set_option backward.isDefEq.respectTransparency false

namespace EquivariantObject.CenterAction
open scoped CenterAction
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {G : Type} [Group G] [CategoricalGroupAction G D] [MonoidalGroupAction G D]
    (W : EquivariantObject G D ⥤ C) [W.Monoidal] [W.IsEquivalence]
    {F : C ⥤ D} [F.Monoidal]
local notation "M" => comparison G D ⋙ FusionCenter.mapEquivalence W
local notation "V" => (M) ⋙ Center.forget C
local notation "P" => comparison G D ⋙ Center.forget (EquivariantObject G D)

theorem vertical : MonoidallyIsomorphic (V) ((P) ⋙ W) :=
  (MonoidallyIsomorphic.assoc _ _ _).trans
    (((FusionCenter.mapEquivalence_forget W).whiskerLeft _).trans
      (MonoidallyIsomorphic.assoc _ _ _).symm)

/-- Both composites have the original central carrier and identity constraints. -/
theorem carrier_square (G D : Type*) [Group G] [Category* D] [MonoidalCategory D]
    [CategoricalGroupAction G D] [MonoidalGroupAction G D] :
    MonoidallyIsomorphic ((comparison G D ⋙ Center.forget (EquivariantObject G D)) ⋙ forget G D)
      (forget G (Center D) ⋙ Center.forget D) := by
  let i : (comparison G D ⋙ Center.forget (EquivariantObject G D)) ⋙ forget G D ≅
      forget G (Center D) ⋙ Center.forget D :=
    NatIso.ofComponents (fun X => Iso.refl X.obj.1)
      (fun f => (Category.comp_id f.hom.f).trans (Category.id_comp _).symm)
  refine ⟨i,⟨?_,fun X Y => ?_⟩⟩
  · change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  · change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp

theorem square (q : MonoidallyIsomorphic (W ⋙ F) (forget G D)) :
    MonoidallyIsomorphic ((V) ⋙ F) (forget G (Center D) ⋙ Center.forget D) :=
  ((vertical W).whiskerRight F).trans ((MonoidallyIsomorphic.assoc _ _ _).trans
    ((q.whiskerLeft _).trans (carrier_square G D)))

end EquivariantObject.CenterAction
end CatLib
