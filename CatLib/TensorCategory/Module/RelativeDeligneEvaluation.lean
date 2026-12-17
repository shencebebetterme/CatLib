/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:09:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedComposition
public import CatLib.TensorCategory.Module.RelativeDelignePairs

/-! # A relative Deligne product criterion using evaluation

If every arrow between pure tensors is represented uniquely by a map
`m → p ⊙ [n,q]`, the balancing determines its image under any balanced
functor. Retract density then suffices for the universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v u
variable {D M N P E : Type*} [Category* D] [MonoidalCategory D] [Category* M] [Category* N]
    [Category* P] [Category* E] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (T : BalancedBifunctor D M N P)

/-- A family of evaluations for which contraction gives the Hom formula. -/
structure Evaluations where
  hom : N → N → D
  ev : ∀ n q, hom n q ⊙ₗ n ⟶ q
  factors : ∀ {n q : N} {x : D} (g : x ⊙ₗ n ⟶ q), ∃ a : x ⟶ hom n q, a ⊵ₗ n ≫ ev n q = g
  bijective : ∀ (m p : M) (n q : N),
    Function.Bijective (fun f : m ⟶ p ⊙ᵣ hom n q => T.contract (hom n q) f (ev n q))

variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian E]
    [Linear k M] [Linear k N] [Linear k P] [Linear k E]
    (R : RightExactBalancedFunctor D M N P k)

def contractLinear (m p : M) {n q : N} (x : D) (g : x ⊙ₗ n ⟶ q) :
    (m ⟶ p ⊙ᵣ x) →ₗ[k] (R.obj.toFunctor.obj (m,n) ⟶ R.obj.toFunctor.obj (p,q)) := by
  let F := Prod.sectL M n ⋙ R.obj.toFunctor
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (R.property.1 n).1
  let : F.Linear k := (R.property.1 n).2
  exact {
    toFun := fun f => R.obj.contract x f g
    map_add' := fun f h => by
      change F.map (f + h) ≫ _ = _
      rw [Functor.map_add, Preadditive.add_comp]
      rfl
    map_smul' := fun r f => by
      change F.map (r • f) ≫ _ = _
      rw [Functor.map_smul, Linear.smul_comp]
      rfl }

namespace Evaluations
variable {R} (w : R.obj.Evaluations) (B : RightExactBalancedFunctor D M N E k)
    {m p : M} {n q : N}

/-- Transfer pair morphisms by evaluating the same factorization in `B`. -/
def transfer (a b : M × N) :
    (R.obj.toFunctor.obj a ⟶ R.obj.toFunctor.obj b) →ₗ[k]
      (B.obj.toFunctor.obj a ⟶ B.obj.toFunctor.obj b) :=
  (contractLinear B a.1 b.1 _ (w.ev a.2 b.2)).comp
    (LinearEquiv.ofBijective (contractLinear R a.1 b.1 _ (w.ev a.2 b.2))
      (w.bijective a.1 b.1 a.2 b.2)).symm.toLinearMap

theorem transfer_ev (f : m ⟶ p ⊙ᵣ w.hom n q) :
    w.transfer B (m,n) (p,q) (R.obj.contract _ f (w.ev n q)) =
      B.obj.contract _ f (w.ev n q) := by
  let e := LinearEquiv.ofBijective (contractLinear R m p _ (w.ev n q)) (w.bijective m p n q)
  exact congrArg (contractLinear B m p _ (w.ev n q)) (e.symm_apply_apply f)

theorem transfer_contract (x : D) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    w.transfer B (m,n) (p,q) (R.obj.contract x f g) = B.obj.contract x f g := by
  obtain ⟨a, rfl⟩ := w.factors g
  rw [← contract_dinatural, ← contract_dinatural, transfer_ev]

def pairMaps : PairMaps k R.obj B.obj where
  map := w.transfer B
  map_comp := by
    rintro ⟨m,n⟩ ⟨p,q⟩ ⟨r,s⟩ f g
    obtain ⟨a, rfl⟩ := (w.bijective m p n q).2 f
    obtain ⟨b, rfl⟩ := (w.bijective p r q s).2 g
    rw [contract_comp, transfer_contract, transfer_contract, transfer_contract, contract_comp]
  map_pure := by
    rintro ⟨m,n⟩ ⟨p,q⟩ ⟨f,g⟩
    rw [← R.obj.contract_unit f g, transfer_contract, contract_unit]
  map_balance m x n := by
    have h := w.transfer_contract B x (𝟙 (m ⊙ᵣ x)) (𝟙 (x ⊙ₗ n))
    unfold contract at h
    rw [show (𝟙 (m ⊙ᵣ x) ×ₘ 𝟙 n) = 𝟙 _ from rfl, show (𝟙 m ×ₘ 𝟙 (x ⊙ₗ n)) = 𝟙 _ from rfl,
      R.obj.toFunctor.map_id, R.obj.toFunctor.map_id, B.obj.toFunctor.map_id, B.obj.toFunctor.map_id,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id] at h
    exact h

/-- The evaluation Hom formula and density imply the balanced universal property. -/
def relativeProduct [∀ W : P, Projective W]
    (dense : ∀ W, ∃ a : M × N, Nonempty (Retract W (R.obj.toFunctor.obj a))) :
    RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k := by
  refine RelativeDeligneTensorProduct.ofPairMaps R dense (fun _ _ _ _ B => ⟨w.pairMaps B⟩) ?_
  rintro E _ _ _ F G α ⟨m,n⟩ ⟨p,q⟩ f
  obtain ⟨a, rfl⟩ := (w.bijective m p n q).2 f
  rw [← postcompose_contract, ← postcompose_contract]
  exact α.contract_naturality _ _ _

end Evaluations
end CatLib.BalancedBifunctor
