/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:59:13 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Translations
public import CatLib.TensorCategory.Module.PairingLineators
public import CatLib.TensorCategory.Module.BalancedTripleLift
public import CatLib.TensorCategory.Module.FreeBimoduleFamily

/-! # The right module maps on the slices of a balanced functor

Naturality, the left lineator and the balancing of an exterior product
give maps of module functors over the outside right action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
universe v u

namespace ModuleFunctor

variable {C M N P Q : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [MonoidalLeftAction C M] [Category* N] [MonoidalLeftAction C N]
    [Category* P] [MonoidalLeftAction C P] [Category* Q] [MonoidalLeftAction C Q]

/-- The module associator has identity components on objects. -/
def associator (F : ModuleFunctor C M N) (S : ModuleFunctor C N P) (G : ModuleFunctor C P Q) :
    (F.comp S).comp G ≅ F.comp (S.comp G) :=
  isoMk (CategoryTheory.Functor.associator _ _ _)
    (fun c x => by
      simp only [comp_lineator, CategoryTheory.Functor.associator_hom_app,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.map_comp]
      erw [Category.comp_id, actionHomRight_id, Category.id_comp, Category.assoc]
      rfl)
    (fun c x => by
      simp only [comp_lineator, CategoryTheory.Functor.associator_inv_app,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.map_comp]
      erw [Category.comp_id, actionHomRight_id, Category.id_comp, Category.assoc]
      rfl)

theorem comp_comm_iff (F : ModuleFunctor C M N) (S : ModuleFunctor C N P)
    (G : ModuleFunctor C M P) (a : (F.comp S).toFunctor ⟶ G.toFunctor) :
    IsModuleNatTrans C a ↔ ∀ (c : C) (x : M),
      δₗ S.toFunctor c (F.toFunctor.obj x) ≫ c ⊴ₗ a.app x =
        S.toFunctor.map (μₗ F.toFunctor c x) ≫ a.app (c ⊙ₗ x) ≫ δₗ G.toFunctor c x := by
  refine forall_congr' fun c => forall_congr' fun x => ?_
  rw [comp_lineator, ← cancel_epi (δₗ S.toFunctor c (F.toFunctor.obj x)),
    ← cancel_mono (δₗ G.toFunctor c x)]
  simp only [Category.assoc, μₗ_comp_δₗ, δₗ_comp_μₗ_assoc, Category.comp_id]
  exact eq_comm

end ModuleFunctor

namespace FiniteBimoduleCategory
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "B" => T.tensor.obj
local notation "K" => T.outer.rightSlice

def translateLeft (M : FiniteBimoduleCategory.{u,v} k C D) (X : C) :
    ModuleFunctor Dᴹᵒᵖ M.carrier M.carrier :=
  { toFunctor := actionLeft M.carrier X, linear := M.bimodule.flipTranslation X }

/-- A change in the first input acts by a right module map. -/
def rightSliceMap {x x' : M.carrier} (a : x ⟶ x') : K x ⟶ K x' :=
  ⟨(B).secondMap a, fun Y n => (T.outer.right_naturality a n Y.unmop).symm⟩

/-- Left translations are right linear on the exterior product. -/
def rightSliceLeft (x : M.carrier) (X : C) :
    (K x).comp (P.translateLeft X) ⟶ K (X ⊙ₗ x) :=
  ⟨⟨fun y => (T.outer.leftIso X x y).hom, fun _ _ g => T.outer.left_naturality X x g⟩,
    fun Y y => by
      let e := Y.unmop
      let R := MonoidalRightAction.actionRight P.carrier e
      let w := (B).toFunctor.obj (x,y)
      change (δₗ R X w ≫ X ⊴ₗ (T.outer.rightIso x y e).hom) ≫
        (T.outer.leftIso X x (y ⊙ᵣ e)).hom =
          (T.outer.leftIso X x y).hom ⊵ᵣ e ≫ (T.outer.rightIso (X ⊙ₗ x) y e).hom
      apply (cancel_epi (μₗ R X w)).mp
      rw [Category.assoc, μₗ_comp_δₗ_assoc]
      exact (T.outer.interchange X x y e).symm⟩

/-- The middle balancing is itself a right module map. -/
def rightSliceBalance (x : M.carrier) (d : D) :
    K (x ⊙ᵣ d) ⟶ (N.translateLeft d).comp (K x) :=
  ⟨⟨fun y => ((B).balance x d y).hom, fun _ _ g => (B).balance_second x d g⟩,
    fun Y y => by
      let e := Y.unmop
      let R := MonoidalRightAction.actionRight N.carrier e
      change (T.outer.rightIso (x ⊙ᵣ d) y e).hom ≫ ((B).balance x d (y ⊙ᵣ e)).hom =
        ((B).balance x d y).hom ⊵ᵣ e ≫ (T.outer.rightIso x (d ⊙ₗ y) e).hom ≫
          ((B).second x).map (δₗ R d y)
      apply (cancel_mono (((B).second x).map (μₗ R d y))).mp
      erw [Category.assoc, Category.assoc, Category.assoc,
        ← CategoryTheory.Functor.map_comp, δₗ_comp_μₗ, CategoryTheory.Functor.map_id, Category.comp_id]
      exact T.outer.balance_right x d y e⟩

/-- The left lineator of an endofunctor is a map over the right action. -/
def rightLinearLineator (U : BimoduleFunctor C D M.carrier M.carrier) (X : C) :
    U.asRight.comp (M.translateLeft X) ⟶ (M.translateLeft X).comp U.asRight :=
  ⟨⟨fun x => μₗ U.toFunctor X x, fun _ _ f => μₗ_naturality_right U.toFunctor X f⟩,
    fun Y x => by
      let R := MonoidalRightAction.actionRight M.carrier Y.unmop
      change (δₗ R X (U.toFunctor.obj x) ≫ X ⊴ₗ μₗ U.toFunctor Y x) ≫
          μₗ U.toFunctor X (x ⊙ᵣ Y.unmop) =
        μₗ U.toFunctor X x ⊵ᵣ Y.unmop ≫ μₗ U.toFunctor Y (X ⊙ₗ x) ≫ U.toFunctor.map (δₗ R X x)
      apply (cancel_epi (μₗ R X (U.toFunctor.obj x))).mp
      apply (cancel_mono (U.toFunctor.map (μₗ R X x))).mp
      simp only [Category.assoc, μₗ_comp_δₗ_assoc]
      erw [← U.toFunctor.map_comp, δₗ_comp_μₗ, U.toFunctor.map_id, Category.comp_id]
      exact (U.interchange X x Y.unmop).symm⟩

variable {n : N.carrier} {G : N.endCat} {g : n ⟶ (N.eval n).obj G}

local notation "Z" => (N.endEmbedding.obj G).unmop

/-- Compare right module maps by their components on the left translates of n. -/
theorem IsFreeEnd.rightMap_ext (h : IsFreeEnd G g)
    (S V : ModuleFunctor Eᴹᵒᵖ N.carrier P.carrier)
    (hs : rightExactLinear k N.carrier P.carrier S.toFunctor)
    (hv : rightExactLinear k N.carrier P.carrier V.toFunctor)
    (a b : (Z).asRight.comp S ⟶ V)
    (w : ∀ d : D, S.toFunctor.map (d ⊴ₗ g ≫ μₗ (Z).toFunctor d n) ≫ a.hom.app (d ⊙ₗ n) =
      S.toFunctor.map (d ⊴ₗ g ≫ μₗ (Z).toFunctor d n) ≫ b.hom.app (d ⊙ₗ n)) :
    a = b := by
  refine ModuleFunctor.Hom.ext (h.rightFamily_ext (fun Y => P.rightBy Y.unmop)
    hs hv a.hom b.hom ?_ ?_ w)
  · exact (ModuleFunctor.comp_comm_iff (Z).asRight S V a.hom).mp a.comm
  · exact (ModuleFunctor.comp_comm_iff (Z).asRight S V b.hom).mp b.comm

end FiniteBimoduleCategory
end CatLib
