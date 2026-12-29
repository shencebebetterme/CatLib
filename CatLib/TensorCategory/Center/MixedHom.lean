/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:13:33 +08:00
-/
module

public import CatLib.TensorCategory.Center.MixedEvaluation

/-! # The Hom formula for evaluation of mixed module functors -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u v w
variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (M : MoritaModule k C D) (P : MoritaModule k C E)
local notation "R" => RightExactModuleFunctor C M.carrier P.carrier k
local notation "A" => (DualModuleCategory C M.carrier k)ᴹᵒᵖ
local notation "J" => M.dual.reverseEquivalence.functor
attribute [local instance] RightExactModuleFunctor.abelian
attribute [local instance] preAction preLinear postAction mixedAction actionLeft_preservesFiniteColimits
local notation "H" => RightExactModuleFunctor C M.carrier P.carrier k
open Functor.LaxLeftLinear Functor.LaxRightLinear

local notation "T" => M.evaluated P
local notation "U" => M.dual.endEquivalence

/-- Internal Hom on the mixed module, represented by a composite with the right adjoint. -/
def mixedEvaluations : (T).Evaluations := by
  let r (n : H) := rightAdjointData n P.exactAction
  let adj (n : H) := (r n).2.postcomposeAdjunction M.carrier
  let W (n q : H) := (postcompose M.carrier (r n).1).obj q
  let d (n q : H) := (U).inverse.obj (W n q)
  let i (n q : H) := (U).counitIso.app (W n q)
  let e (n q : H) : d n q ⊙ₗ n ⟶ q :=
    ((adj n).homEquiv ((U).functor.obj (d n q)) q).symm (i n q).hom
  refine ⟨d,e,?_,?_⟩
  · intro n q x g
    let b := (adj n).homEquiv ((U).functor.obj x) q g
    let a := (U).functor.preimage (b ≫ (i n q).inv)
    refine ⟨a,?_⟩
    change (postcompose M.carrier n).map ((U).functor.map a) ≫
      ((adj n).homEquiv _ q).symm (i n q).hom = _
    rw [← (adj n).homEquiv_naturality_left_symm]
    dsimp only [a]
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Equiv.symm_apply_apply _ _
  · intro m p n q
    let j := (evaluation k C M.carrier p).mapIso (i n q)
    let b := (Iso.homCongr (Iso.refl m) j).trans
      ((r n).2.adj.homEquiv m (q.obj.toFunctor.obj p)).symm
    suffices h : (fun f : m ⟶ p ⊙ᵣ d n q => (T).contract (d n q) f (e n q)) = b from
      h.symm ▸ b.bijective
    funext f
    change ((T).first n).map f ≫ 𝟙 _ ≫ ((T).second p).map (e n q) =
      ((r n).2.adj.homEquiv m _).symm (𝟙 m ≫ f ≫ j.hom)
    rw [M.eval_first P, M.eval_second P, Category.id_comp, Category.id_comp,
      (r n).2.adj.homEquiv_naturality_left_symm]
    change _ ≫ (n.obj.toFunctor.map j.hom ≫ 𝟙 _ ≫
      (r n).2.adj.counit.app (q.obj.toFunctor.obj p) ≫ 𝟙 _) =
      _ ≫ n.obj.toFunctor.map j.hom ≫ (r n).2.adj.counit.app _
    simp

end CatLib.MoritaModule
