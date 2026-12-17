/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:27:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.JointLineator

/-! # The simultaneous lineator of a bimodule endofunctor

Moving a functor through `F(X ⊙ m)` first uses the left lineator at
`X`, then its evaluation lineator at `F`. The bimodule interchange
is precisely what is needed for a pair of successive evaluations.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
attribute [local instance 2000] MonoidalLeftAction.monoidalOppositeLeftAction
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M

namespace JointLineator
variable (U : BimoduleFunctor C (RightExactModuleFunctor C M M k) M M)
local notation "H" => U.toFunctor

abbrev leftMap (X : C) (m : M) : X ⊙ₗ (H).obj m ⟶ (H).obj (X ⊙ₗ m) :=
  μₗ (H) X m
abbrev rightMap (Y : D) (m : M) : (carrier Y).obj ((H).obj m) ⟶ (H).obj ((carrier Y).obj m) :=
  μₗ U.asRight.toFunctor Y m

local notation "L" => leftMap U
local notation "R₀" => rightMap U

@[reassoc] theorem right_natural (Y : D) {m n : M} (f : m ⟶ n) :
    (carrier Y).map ((H).map f) ≫ R₀ Y n = R₀ Y m ≫ (H).map ((carrier Y).map f) :=
  μₗ_naturality_right U.asRight.toFunctor Y f

@[reassoc] theorem right_change {Y Z : D} (f : Y ⟶ Z) (m : M) :
    f.unmop.hom.hom.app ((H).obj m) ≫ R₀ Z m =
      R₀ Y m ≫ (H).map (f.unmop.hom.hom.app m) :=
  μₗ_naturality_left U.asRight.toFunctor f m

@[reassoc] theorem right_tensor (Y Z : D) (m : M) :
    R₀ (Y ⊗ Z) m = (carrier Y).map (R₀ Z m) ≫ R₀ Y ((carrier Z).obj m) := by
  have e := μₗ_associativity U.asRight.toFunctor Y Z m
  change R₀ (Y ⊗ Z) m ≫ (H).map (𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _) ≫ (carrier Y).map (R₀ Z m) ≫ R₀ Y ((carrier Z).obj m) at e
  erw [Category.id_comp, (H).map_id, Category.comp_id, Category.id_comp, Category.id_comp] at e
  exact e

theorem mixed (X : C) (Y : D) (m : M) :
    (carrier Y).map (L X m) ≫ R₀ Y (X ⊙ₗ m) ≫ (H).map (μₗIso (carrier Y) X m).inv =
      (μₗIso (carrier Y) X ((H).obj m)).inv ≫ X ⊴ₗ R₀ Y m ≫ L X ((carrier Y).obj m) := by
  have h : (μₗIso (carrier Y) X ((H).obj m)).hom ≫ (carrier Y).map (L X m) ≫
      R₀ Y (X ⊙ₗ m) = X ⊴ₗ R₀ Y m ≫ L X ((carrier Y).obj m) ≫
      (H).map (μₗIso (carrier Y) X m).hom := U.interchange X m Y.unmop
  simpa [← (H).map_comp] using (μₗIso (carrier Y) X ((H).obj m)).inv ≫= h =≫ (H).map (μₗIso (carrier Y) X m).inv

theorem inner (X Y : C) (Z : D) (m : M) :
    (carrier Z).map (L (X ⊗ Y) m) ≫ R₀ Z ((X ⊗ Y) ⊙ₗ m) ≫
      (H).map ((carrier Z).map (αₗ X Y m).hom ≫ (μₗIso (carrier Z) X (Y ⊙ₗ m)).inv) =
    ((carrier Z).map (αₗ X Y ((H).obj m)).hom ≫
      (μₗIso (carrier Z) X (Y ⊙ₗ (H).obj m)).inv) ≫
      X ⊴ₗ ((carrier Z).map (L Y m) ≫ R₀ Z (Y ⊙ₗ m)) ≫ L X ((carrier Z).obj (Y ⊙ₗ m)) := by
  rw [(H).map_comp, ← right_natural_assoc, ← (carrier Z).map_comp_assoc]
  unfold leftMap
  rw [μₗ_associativity, (carrier Z).map_comp, (carrier Z).map_comp,
    Category.assoc, Category.assoc, mixed]
  simp

/-- The lineator of a regular bimodule endofunctor through evaluation and translation. -/
def ofBimodule : JointLineator (k := k) (C := C) (H) where
  iso P m := (carrier P.2).mapIso (μₗIso (H) P.1 m) ≪≫
    μₗIso U.asRight.toFunctor P.2 (P.1 ⊙ₗ m)
  left := by
    rintro ⟨X,Y⟩ ⟨X',Y'⟩ ⟨f,g⟩ m
    change ((carrier Y).map (f ⊵ₗ (H).obj m) ≫ g.unmop.hom.hom.app (X' ⊙ₗ (H).obj m)) ≫
        (carrier Y').map (L X' m) ≫ R₀ Y' (X' ⊙ₗ m) =
      ((carrier Y).map (L X m) ≫ R₀ Y (X ⊙ₗ m)) ≫
        (H).map ((carrier Y).map (f ⊵ₗ m) ≫ g.unmop.hom.hom.app (X' ⊙ₗ m))
    erw [Category.assoc, ← g.unmop.hom.hom.naturality_assoc, right_change, ← (carrier Y).map_comp_assoc]
    unfold leftMap
    rw [μₗ_naturality_left, (carrier Y).map_comp, Category.assoc, right_natural_assoc,
      (H).map_comp, Category.assoc]
  right := by
    rintro ⟨X,Y⟩ m n f
    change (carrier Y).map (X ⊴ₗ (H).map f) ≫ (carrier Y).map (L X n) ≫ R₀ Y (X ⊙ₗ n) =
      ((carrier Y).map (L X m) ≫ R₀ Y (X ⊙ₗ m)) ≫ (H).map ((carrier Y).map (X ⊴ₗ f))
    unfold leftMap
    rw [← (carrier Y).map_comp_assoc, μₗ_naturality_right,
      (carrier Y).map_comp, Category.assoc, right_natural, Category.assoc]
  assoc := by
    rintro ⟨X,W⟩ ⟨Y,Z⟩ m
    change ((carrier W).map ((carrier Z).map (L (X ⊗ Y) m)) ≫ R₀ (W ⊗ Z) ((X ⊗ Y) ⊙ₗ m)) ≫
        (H).map ((carrier W).map ((carrier Z).map (αₗ X Y m).hom ≫
          (μₗIso (carrier Z) X (Y ⊙ₗ m)).inv)) =
      (carrier W).map ((carrier Z).map (αₗ X Y ((H).obj m)).hom ≫
          (μₗIso (carrier Z) X (Y ⊙ₗ (H).obj m)).inv) ≫
        (carrier W).map (X ⊴ₗ ((carrier Z).map (L Y m) ≫ R₀ Z (Y ⊙ₗ m))) ≫
          (carrier W).map (L X ((carrier Z).obj (Y ⊙ₗ m))) ≫ R₀ W _
    erw [Category.assoc, right_tensor_assoc, ← right_natural, ← (carrier W).map_comp_assoc (R₀ Z _),
      ← (carrier W).map_comp_assoc, inner]
    simp only [Functor.map_comp, Category.assoc]

theorem ofBimodule_l (X : C) (m : M) : ((ofBimodule U).l X m).hom = L X m := by
  have e := μₗ_unitality (C := (RightExactModuleFunctor C M M k)ᴹᵒᵖ) U.asRight.toFunctor (X ⊙ₗ m)
  change (𝟙 _ ≫ 𝟙 _) = R₀ (𝟙_ D) (X ⊙ₗ m) ≫ (H).map (𝟙 _ ≫ 𝟙 _) at e
  erw [Category.id_comp, Category.id_comp, (H).map_id, Category.comp_id] at e
  change L X m ≫ R₀ (𝟙_ D) (X ⊙ₗ m) = _
  erw [← e, Category.comp_id]

theorem ofBimodule_r (Y : D) (m : M) : ((ofBimodule U).r Y m).hom = R₀ Y m := by
  change (carrier Y).map (λₗ[C] ((H).obj m)).inv ≫
    ((carrier Y).map (L (𝟙_ C) m) ≫ R₀ Y ((𝟙_ C) ⊙ₗ m)) ≫
      (H).map ((carrier Y).map (λₗ[C] m).hom) = _
  rw [Category.assoc, ← right_natural, ← (carrier Y).map_comp_assoc (L _ _)]
  unfold leftMap
  rw [← μₗ_unitality, ← (carrier Y).map_comp_assoc, Iso.inv_hom_id,
    (carrier Y).map_id, Category.id_comp]

end JointLineator
end CatLib.DualModuleCategory
