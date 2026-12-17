/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:46:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitHomMonoidal
public import CatLib.TensorCategory.Module.FiberVec

/-! # Recovering a fiber functor from a module category equivalent to Vec

The equivalence is represented by the simple object m. The same
composition maps that give the product of the fiber functor make
Hom(m,−) a module equivalence, not just an equivalence of categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrbitHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxMonoidal
open scoped MonoidalLeftAction TensorProduct CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false

universe u w
variable (k : Type u) [Field k] {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
variable (C : Type*) [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k] (m : M)

variable [RigidCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)]
  [IsAlgClosed k] [Simple m] [(hom k m).IsEquivalence]

open Functor.LaxLeftLinear Functor.OplaxMonoidal Functor.Monoidal

/-- The orbit of a simple generator defines an exact faithful tensor functor. -/
def fiber : FiniteFiberFunctor k C where
  F := functor k C m
  monoidal := monoidal k C m
  fiber := by
    let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
    let : (actionRight C m).Faithful := faithful_of_detects_zero (actionRight C m)
      (actionRight_detects_zero (C := C) m (Simple.not_isZero _))
    let : PreservesFiniteLimits (ModuleCat.isFG k).ι :=
      inferInstanceAs (PreservesFiniteLimits (forget₂ (FGModuleCat.{u} k) (ModuleCat k)))
    let : PreservesFiniteColimits (ModuleCat.isFG k).ι :=
      inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat.{u} k) (ModuleCat k)))
    let := monoidal k C m
    refine ⟨?_, ?_, ?_, ?_, fun X => (functor k C m).obj X |>.property⟩ <;>
      unfold functor <;> infer_instance

local notation "F" => functor k C m
local notation "H" => hom k m

/-- The module constraints on the representing equivalence are the composition maps. -/
@[instance_reducible] def leftLinear :
    letI := RestrictAction.action (fiber k C m).F (FGModuleCat.{u} k)
    (hom k m).LeftLinear C := by
  let := monoidal k C m
  let := RestrictAction.action (F) (FGModuleCat.{u} k)
  letI : (H).LaxLeftLinear C := {
    μₗ := comparison k C m
    μₗ_naturality_left := by
      intro X Y f n
      apply FGModuleCat.hom_ext
      refine TensorProduct.ext' fun a b => ?_
      change (a ≫ f ⊵ₗ m) ≫ Y ⊴ₗ b = (a ≫ X ⊴ₗ b) ≫ f ⊵ₗ n
      erw [Category.assoc, Category.assoc, action_exchange]
    μₗ_naturality_right := by
      intro X n p f
      apply FGModuleCat.hom_ext
      refine TensorProduct.ext' fun a b => ?_
      change a ≫ X ⊴ₗ (b ≫ f) = (a ≫ X ⊴ₗ b) ≫ X ⊴ₗ f
      rw [actionHomRight_comp, Category.assoc]
    μₗ_associativity := by
      intro X Y n
      change comparison k C m (X ⊗ Y) n ≫ (H).map (αₗ X Y n).hom =
        (δ (F) X Y ▷ (H).obj n ≫ (α_ _ _ _).hom) ≫
          (F).obj X ◁ comparison k C m Y n ≫ comparison k C m X (Y ⊙ₗ n)
      apply (cancel_epi (μ (F) X Y ▷ (H).obj n)).mp
      rw [Category.assoc, whiskerRight_μ_δ_assoc]
      apply FGModuleCat.hom_ext
      refine TensorProduct.ext_threefold fun a b f => ?_
      change (((a ≫ X ⊴ₗ b) ≫ (αₗ X Y m).inv) ≫ (X ⊗ Y) ⊴ₗ f) ≫
        (αₗ X Y n).hom = a ≫ X ⊴ₗ (b ≫ Y ⊴ₗ f)
      simp only [Category.assoc, actionHomRight_comp, tensor_actionHomRight, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
    μₗ_unitality := by
      intro n
      change η (F) ▷ (H).obj n ≫ (λ_ _).hom =
        comparison k C m (𝟙_ C) n ≫ (H).map (λₗ[C] n).hom
      apply (cancel_epi (ε (F) ▷ (H).obj n)).mp
      rw [whiskerRight_ε_η_assoc]
      apply FGModuleCat.hom_ext
      refine TensorProduct.ext' fun r a => ?_
      change r • a = ((r • (λₗ[C] m).inv) ≫ (𝟙_ C) ⊴ₗ a) ≫ (λₗ[C] n).hom
      erw [Category.assoc, ← actionUnitIso_hom_naturality, Linear.smul_comp, Iso.inv_hom_id_assoc] }
  letI (X : C) (n : M) : IsIso (μₗ (H) X n) := comparison_isIso k C m X n
  exact ModuleInternalHom.leftLinearOfIsIso (H)

/-- The representing equivalence remembers the module category structure. -/
def moduleEquivalence : ModuleEquivalence C M (fiber k C m).Vec where
  toFunctor := hom k m
  linear := leftLinear k C m
  isEquivalence := inferInstanceAs ((hom k m).IsEquivalence)

variable {m}

/-- The converse construction in the proof of EGNO 7.12.24 works for
any tensor category with a simple unit. -/
theorem exists_fiber (E : M ≌ FGModuleCat.{u} k) [E.functor.Linear k] :
    ∃ P : FiniteFiberFunctor k C, ∃ e : ModuleEquivalence C M P.Vec, e.toFunctor.Linear k := by
  let m := E.inverse.obj (FGModuleCat.of k k)
  let := FiniteVectorSpaces.simple_line k
  let : Simple m := simple_obj E.inverse _
  let := hom_isEquivalence k m E
  exact ⟨fiber k C m, moduleEquivalence k C m, inferInstanceAs ((hom k m).Linear k)⟩

end CatLib.OrbitHom
