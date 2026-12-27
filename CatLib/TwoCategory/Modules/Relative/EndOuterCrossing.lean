/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:19 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndOuterIso

/-! # The outer half-braiding on exterior tensors

The two equivariance laws of a square compute the half-braiding of
the combined central action on a pure tensor.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj
local notation "K" => mopFunctor P.endCat ⋙ P.toRightExact
local notation "b" m:max n:max => (B).obj (m,n)
local notation "R" A:max Y:max => MonoidalRightAction.actionRight A Y
local notation "L" Z:max => (M.centerLeft.obj Z).1
local notation "H" Z:max => (N.centerRight.obj Z).1
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open Functor.Monoidal Functor.LaxMonoidal

section
variable {T} {F : M ⟶ M} {G : N ⟶ N} {J₀ : P ⟶ P}
local notation "f₀" => F.obj.toFunctor
local notation "g₀" => G.obj.toFunctor
local notation "j₀" => J₀.obj.toFunctor

/-- A bimodule square intertwines the simultaneous outer actions. -/
theorem TensorSquare.outer (a : TensorSquare T T F G J₀)
    (x : C) (y : E) (m : M.carrier) (n : N.carrier) :
    x ⊴ₗ μₗ (j₀) (mop y) (b m n) ≫ μₗ (j₀) x ((b m n) ⊙ᵣ y) ≫
      (j₀).map (outerFrame T x y m n).hom ≫ (a.app (x ⊙ₗ m) (n ⊙ᵣ y)).hom =
    x ⊴ₗ ((a.app m n).hom ⊵ᵣ y) ≫ (outerFrame T x y ((f₀).obj m) ((g₀).obj n)).hom ≫
      (B).map (μₗ (f₀) x m ×ₘ μₗ (g₀) (mop y) n) := by
  change _ ≫ _ ≫ (j₀).map (x ⊴ₗ (T.outer.rightIso m n y).hom ≫ _) ≫ _ =
    _ ≫ (x ⊴ₗ _ ≫ _) ≫ _
  rw [(j₀).map_comp, assoc, ← μₗ_naturality_right_assoc, a.left, assoc,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, assoc (μₗ (j₀) (mop y) (b m n)), a.right,
    actionHomRight_comp, actionHomRight_comp, assoc, assoc]
  erw [reassoc_of% T.outer.left_naturality]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  change (B).map (𝟙 _ ×ₘ μₗ (g₀) (mop y) n) ≫ _ = _
  simp only [← (B).map_comp, prod_comp, id_comp]
  erw [comp_id (μₗ (g₀) (mop y) n)]

end

theorem eval_outer_crossing (X : Center C) (Y : Center E) (F : P.endCat) (p : P.carrier) :
    (P.eval p).map (((P.centerPair.obj (X,Y)).2.β F).hom) =
      X.1 ⊴ₗ μₗ ((K).obj F).obj.toFunctor (mop Y.1) p ≫
        μₗ ((K).obj F).obj.toFunctor X.1 (p ⊙ᵣ Y.1) := by
  let r := ((K).obj F).obj.toFunctor
  change 𝟙 _ ≫ X.1 ⊴ₗ μₗ r (mop Y.1) p ≫ 𝟙 _ ≫ μₗ r X.1 (p ⊙ᵣ Y.1) ≫ 𝟙 _ = _
  rw [id_comp, id_comp, comp_id]

open Functor.OplaxMonoidal

@[reassoc] theorem endTensor_delta_app (F G : M.endCat × N.endCat) (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map (δ (J) F G) ≫
      (P.underlying.obj ((J).obj F)).map (endTensorApp T G.1 G.2 m n).hom ≫
        (endTensorApp T F.1 F.2 ((M.eval m).obj G.1) ((N.eval n).obj G.2)).hom =
      (endTensorApp T (F.1 ⊗ G.1) (F.2 ⊗ G.2) m n).hom := by
  rw [← endTensor_tensor_app, ← (P.eval _).map_comp_assoc, δ_μ, (P.eval _).map_id, id_comp]

theorem outerComparison_crossing (t : Center C × Center E) (F : M.endCat) (G : N.endCat) :
    (outerComparison T).hom.app t ▷ (J).obj (F,G) ≫
        ((P.centerPair.obj t).2.β ((J).obj (F,G))).hom =
      μ (J) ((L t.1), (H t.2)) (F,G) ≫
        (J).map (((M.centerLeft.obj t.1).2.β F).hom ×ₘ ((N.centerRight.obj t.2).2.β G).hom) ≫
        δ (J) (F,G) ((L t.1), (H t.2)) ≫
        (J).obj (F,G) ◁ (outerComparison T).hom.app t := by
  obtain ⟨X,Y⟩ := t
  apply end_ext_on_pairs T
  intro m n
  let q := P.underlying.obj ((J).obj (F,G))
  let l := P.underlying.map (outerIso T X Y).hom
  let a := (M.eval m).obj F
  let c := (N.eval n).obj G
  apply (cancel_mono (q.map (outerFrame T X.1 Y.1 m n).hom ≫
    (endTensorApp T F G (X.1 ⊙ₗ m) (n ⊙ᵣ Y.1)).hom)).mp
  simp only [(P.eval _).map_comp, assoc]
  erw [eval_outer_crossing X Y]
  rw [assoc (X.1 ⊴ₗ _)]
  have w := (tensorMapSquare T T ((U).obj F) ((V).obj G)).outer X.1 Y.1 m n
  erw [w]
  have nat := l.naturality (endTensorApp T F G m n).hom
  erw [← reassoc_of% nat, outerIso_app_assoc T X Y a c]
  let u := (P.eval (b m n)).map (outerIso T X Y).hom
  have h : q.map u ≫ q.map (outerFrame T X.1 Y.1 m n).hom =
      q.map (endTensorApp T (L X) (H Y) m n).hom := by
    rw [← q.map_comp, outerIso_app]
  erw [reassoc_of% h, endTensor_delta_app T (F,G) (L X,H Y) m n,
    endMap_pure T ((M.centerLeft.obj X).2.β F).hom ((N.centerRight.obj Y).2.β G).hom,
    endTensor_tensor_app_assoc T (L X,H Y) (F,G) m n]
  rfl

end CatLib.FiniteBimoduleCategory
