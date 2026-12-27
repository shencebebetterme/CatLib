/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:59:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import CatLib.CategoryTheory.Semisimple.DeligneUniversal
public import CatLib.FusionCategory.Morita.BimoduleRelativeCenter
public import CatLib.TensorCategory.Module.DeligneActionCrossing
public import CatLib.TensorCategory.Module.PairMonoidal
public import CatLib.TensorCategory.Module.RightExactEndAction

/-! # Acting on a bimodule category by pairs of translations

The functor of pairs applies the left translation and then evaluates
the dual object given by right translation. Its tensorator exchanges
the middle two actions by the given bimodule interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
  linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory.{z,w} k C D)

local notation "P" => M.carrier
local notation "A" => C × Dᴹᵒᵖ
local notation "R" => M.rightActionDual

/-- A left translation followed by a right translation. -/
def pureAction : A ⥤ RightExactLinearFunctor k P P :=
  (𝟭 C).prod (R) ⋙ DualModuleCategory.PairEvaluation.pure k C P

instance : M.pureAction.Monoidal := by unfold pureAction; infer_instance

theorem pureAction_map {a b : A} (f : a ⟶ b) (m : P) :
    (M.pureAction.map f).hom.app m =
      ((f.1 ⊵ₗ m) ⊵ᵣ a.2.unmop) ≫ ((b.1 ⊙ₗ m) ⊴ᵣ f.2.unmop) := rfl

theorem pureAction_μ (a b : A) (m : P) :
    (μ M.pureAction a b).hom.app m =
      ((μₗ (MonoidalRightAction.actionRight P b.2.unmop) a.1 (b.1 ⊙ₗ m) ≫
        (αₗ a.1 b.1 m).inv ⊵ᵣ b.2.unmop) ⊵ᵣ a.2.unmop) ≫
        (αᵣ ((a.1 ⊗ b.1) ⊙ₗ m) b.2.unmop a.2.unmop).inv := by
  change _ ≫ ((((𝟙 (a.1 ⊗ b.1) ⊵ₗ m) ⊵ᵣ b.2.unmop) ⊵ᵣ a.2.unmop) ≫ _) = _
  rw [id_actionHomLeft, MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  rfl

instance (Y : Dᴹᵒᵖ) : (Prod.sectL C Y ⋙ M.pureAction).Additive where
  map_add {X Z f g} := by
    apply ObjectProperty.hom_ext
    ext m
    let : (actionRight C m).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt m).1
    let : (MonoidalRightAction.actionRight P Y.unmop).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (M.rightBy Y.unmop).1
    change ((MonoidalRightAction.actionRight P Y.unmop).map ((actionRight C m).map (f+g)) ≫ ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop)) =
      ((MonoidalRightAction.actionRight P Y.unmop).map ((actionRight C m).map f) ≫ ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop)) +
      ((MonoidalRightAction.actionRight P Y.unmop).map ((actionRight C m).map g) ≫ ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop))
    rw [Functor.map_add, Functor.map_add, Preadditive.add_comp]

instance (Y : Dᴹᵒᵖ) : (Prod.sectL C Y ⋙ M.pureAction).Linear k where
  map_smul {X Z} f r := by
    apply ObjectProperty.hom_ext
    ext m
    let : (MonoidalRightAction.actionRight P Y.unmop).Linear k := (M.rightBy Y.unmop).2
    change ((MonoidalRightAction.actionRight P Y.unmop).map ((actionRight C m).map (r • f)) ≫ ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop)) =
      r • ((MonoidalRightAction.actionRight P Y.unmop).map ((actionRight C m).map f) ≫ ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop))
    rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp]

instance (X : C) : (Prod.sectR X Dᴹᵒᵖ ⋙ M.pureAction).Additive where
  map_add {Y Z f g} := by
    apply ObjectProperty.hom_ext
    ext m
    let G := MonoidalRightAction.actionLeft D (X ⊙ₗ m)
    let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt _).1
    change ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop ≫ G.map (f.unmop + g.unmop)) =
      ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop ≫ G.map f.unmop) + ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop ≫ G.map g.unmop)
    rw [G.map_add, Preadditive.comp_add]

instance (X : C) : (Prod.sectR X Dᴹᵒᵖ ⋙ M.pureAction).Linear k where
  map_smul {Y Z} f r := by
    apply ObjectProperty.hom_ext
    ext m
    let G := MonoidalRightAction.actionLeft D (X ⊙ₗ m)
    let : G.Linear k := (M.rightAt _).2
    change ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop ≫ G.map (r • f.unmop)) =
      r • ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop ≫ G.map f.unmop)
    rw [G.map_smul, Linear.comp_smul]

local notation "I" => BimoduleCategory.pairInterchange C D P
local notation "L₁" => curriedActionMop C P
local notation "R₁" => curriedActionMop Dᴹᵒᵖ P

theorem pureAction_join (a b : A) (m : P) :
    (μ M.pureAction a b).hom.app m = ((I).join a b).unmop.app m := by
  rw [pureAction_μ, PairInterchange.join, MonoidalCategory.tensorHom_def']
  let w := μₗ (MonoidalRightAction.actionRight P b.2.unmop) a.1 (b.1 ⊙ₗ m)
  let t := (αₗ a.1 b.1 m).inv
  let h := (αᵣ ((a.1 ⊗ b.1) ⊙ₗ m) b.2.unmop a.2.unmop).inv
  change ((w ≫ t ⊵ᵣ b.2.unmop) ⊵ᵣ a.2.unmop) ≫ h =
    (𝟙 _ ≫ ((𝟙 _ ≫ w ≫ 𝟙 _) ⊵ᵣ a.2.unmop) ≫ 𝟙 _) ≫
      ((t ⊵ᵣ b.2.unmop) ⊵ᵣ a.2.unmop) ≫ h
  simp

variable {E : Type*} [Category* E] [MonoidalCategory E]
    (J : C × Dᴹᵒᵖ ⥤ E) [J.Monoidal] (G : E ⥤ RightExactLinearFunctor k M.carrier M.carrier)
    [G.Monoidal] (e : J ⋙ G ≅ M.pureAction) [e.hom.IsMonoidal]

/-- A monoidal lift of the pair action realizes the ordered product, with
the original interchange of the bimodule category. -/
def purePresentation :
    letI := RightExactLinearFunctor.action k G
    PairInterchange.Presentation (I) (J ⋙ curriedActionMop E P) := by
  let := RightExactLinearFunctor.action k G
  refine {
    iso := fun a => ((rightExactLinear k P P).ι.mapIso (e.app a)).mop
    naturality := ?_
    tensor := ?_ }
  · intro a b f
    apply Quiver.Hom.unmop_inj
    ext m
    rw [MonoidalCategory.tensorHom_def']
    exact congrArg (fun t => t.hom.app m) (e.hom.naturality f)
  · intro a b
    apply Quiver.Hom.unmop_inj
    ext m
    have h := congrArg (fun t => t.hom.app m)
      (NatTrans.IsMonoidal.tensor (τ := e.hom) a b)
    change ((αₗ (J.obj a) (J.obj b) m).inv ≫ μ J a b ⊵ₗ m) ≫
      (e.hom.app (a ⊗ b)).hom.app m = _ ≫ ((I).join a b).unmop.app m
    rw [RightExactLinearFunctor.actionAssoc_inv k G, ← M.pureAction_join]
    exact h

end CatLib.FiniteSemisimpleBimoduleCategory
