/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:06:54 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact
public import CatLib.TwoCategory.Modules.Relative.BalancedSquare

/-! # Maps out of an exterior product of bimodule endofunctors

Such a map is a balanced natural transformation on the two inputs
which intertwines both outer actions. We use the actual relative
Deligne restriction equivalence and test module naturality on pure
tensors.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (F : M.endCat) (G : N.endCat) (H : P.endCat)

local notation "U" => (M.endEmbedding.obj F).unmop.toFunctor
local notation "W" => (N.endEmbedding.obj G).unmop.toFunctor
local notation "V" => (P.endEmbedding.obj H).unmop.toFunctor
local notation "B" => T.tensor.obj
local notation "L" => T.outer.leftIso
local notation "R" => T.outer.rightIso
local notation "A" x:max y:max => (B).toFunctor.obj (x,y)
local notation "J" => (endTensor T).obj (F,G)

/-- A balanced family commuting with both outer actions. -/
structure EndFamily where
  hom : (B).precompose (M.endEmbedding.obj F).unmop.asRight.toFunctor (W) ⟶ (B).postcompose (V)
  left (X : C) (x : M.carrier) (y : N.carrier) :
    (L X ((U).obj x) ((W).obj y)).hom ≫
      ((B).first ((W).obj y)).map (μₗ (U) X x) ≫ hom.hom.app (X ⊙ₗ x,y) =
    X ⊴ₗ hom.hom.app (x,y) ≫ μₗ (V) X (A x y) ≫ (V).map (L X x y).hom
  right (Y : E) (x : M.carrier) (y : N.carrier) :
    (R ((U).obj x) ((W).obj y) Y).hom ≫
      ((B).second ((U).obj x)).map (μₗ (W) (mop Y) y) ≫ hom.hom.app (x,y ⊙ᵣ Y) =
    hom.hom.app (x,y) ⊵ᵣ Y ≫ μₗ (V) (mop Y) (A x y) ≫ (V).map (R x y Y).hom

namespace EndFamily

variable {T F G H}
local notation "d" => tensorMapSquare T T (M.toRightExact.obj (mop F)) (N.toRightExact.obj (mop G))
local notation "h₀" => TensorSquare.tensorMap_balanced T T
  (M.toRightExact.obj (mop F)) (N.toRightExact.obj (mop G))
local notation "Q" => (P.endEmbedding.obj (J)).unmop.toFunctor

abbrev app (a : EndFamily T F G H) (x : M.carrier) (y : N.carrier) :
    A ((U).obj x) ((W).obj y) ⟶ (V).obj (A x y) := a.hom.hom.app (x,y)

variable (a : EndFamily T F G H)

/-- Convert a balanced family into an ordinary transformation on the product. -/
theorem exists_map :
    ∃ t : (Q) ⟶ (V), ∀ x y, t.app (A x y) = (endTensorApp T F G x y).hom ≫ a.app x y := by
  let i := (d).exteriorIso (h₀)
  let U₀ : RightExactLinearFunctor k P.carrier P.carrier := ⟨(Q),P.underlying_rightExact (J)⟩
  let V₀ : RightExactLinearFunctor k P.carrier P.carrier := ⟨(V),P.underlying_rightExact H⟩
  let r := relativeDeligneRestriction P.carrier k T.tensor
  let : r.IsEquivalence := T.universal _
  let b : r.obj U₀ ⟶ r.obj V₀ := ObjectProperty.homMk (i.hom ≫ a.hom)
  obtain ⟨t,ht⟩ := r.map_surjective b
  exact ⟨t.hom,fun x y => congrArg (fun w => w.hom.hom.app (x,y)) ht⟩

section Equivariance

variable (r : ∀ x y, T.tensor.obj.toFunctor.obj ((M.eval x).obj F, (N.eval y).obj G) ⟶
      (P.eval (T.tensor.obj.toFunctor.obj (x,y))).obj H)
    (t : (P.endEmbedding.obj ((endTensor T).obj (F,G))).unmop.toFunctor ⟶
      (P.endEmbedding.obj H).unmop.toFunctor)
    (eq : ∀ x y, t.app (T.tensor.obj.toFunctor.obj (x,y)) =
      (endTensorApp T F G x y).hom ≫ r x y)

include eq in
theorem left_iff (X : C) (x : M.carrier) (y : N.carrier) :
    μₗ (Q) X (A x y) ≫ t.app (X ⊙ₗ (A x y)) = X ⊴ₗ t.app (A x y) ≫ μₗ (V) X (A x y) ↔
    (L X ((U).obj x) ((W).obj y)).hom ≫
      ((B).first ((W).obj y)).map (μₗ (U) X x) ≫ r (X ⊙ₗ x) y =
    X ⊴ₗ r x y ≫ μₗ (V) X (A x y) ≫ (V).map (L X x y).hom := by
  have w : μₗ (Q) X (A x y) ≫ (Q).map (L X x y).hom ≫ (endTensorApp T F G (X ⊙ₗ x) y).hom =
      X ⊴ₗ (endTensorApp T F G x y).hom ≫ (L X ((U).obj x) ((W).obj y)).hom ≫
        ((B).first ((W).obj y)).map (μₗ (U) X x) := (d).left X x y
  erw [← cancel_mono ((V).map (L X x y).hom), Category.assoc, Category.assoc _ (μₗ (V) X _),
    ← t.naturality, eq, eq, reassoc_of% w, actionHomRight_comp, Category.assoc,
    cancel_epi]
  rfl

include eq in
theorem right_iff (Y : E) (x : M.carrier) (y : N.carrier) :
    μₗ (Q) (mop Y) (A x y) ≫ t.app ((A x y) ⊙ᵣ Y) =
      t.app (A x y) ⊵ᵣ Y ≫ μₗ (V) (mop Y) (A x y) ↔
    (R ((U).obj x) ((W).obj y) Y).hom ≫
      ((B).second ((U).obj x)).map (μₗ (W) (mop Y) y) ≫ r x (y ⊙ᵣ Y) =
    r x y ⊵ᵣ Y ≫ μₗ (V) (mop Y) (A x y) ≫ (V).map (R x y Y).hom := by
  have w : μₗ (Q) (mop Y) (A x y) ≫ (Q).map (R x y Y).hom ≫ (endTensorApp T F G x (y ⊙ᵣ Y)).hom =
      (endTensorApp T F G x y).hom ⊵ᵣ Y ≫ (R ((U).obj x) ((W).obj y) Y).hom ≫
        ((B).second ((U).obj x)).map (μₗ (W) (mop Y) y) := (d).right Y x y
  erw [← cancel_mono ((V).map (R x y Y).hom), Category.assoc, Category.assoc _ (μₗ (V) (mop Y) _),
    ← t.naturality, eq, eq, reassoc_of% w, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, cancel_epi]
  rfl

end Equivariance

/-- Every equivariant balanced family descends to a bimodule transformation. -/
theorem exists_lift :
    ∃ b : (J) ⟶ H, ∀ x y,
      (P.underlying.map b).app (A x y) = (endTensorApp T F G x y).hom ≫ a.app x y := by
  obtain ⟨t, eq⟩ := a.exists_map
  have l : IsModuleNatTrans C t :=
    moduleNatTrans_of_generators (F := (Q)) (G := (V)) (B).toFunctor.obj
      T.toRelativeDeligneTensorProduct.ext_on_pairs P.leftBy P.leftBy
      (P.underlying_rightExact (J)) (P.underlying_rightExact H) t
      (fun X p => (left_iff a.app t eq X p.1 p.2).mpr (a.left X p.1 p.2))
  have j : IsModuleNatTrans Eᴹᵒᵖ t :=
    moduleNatTrans_of_generators (F := (Q)) (G := (V)) (B).toFunctor.obj
      T.toRelativeDeligneTensorProduct.ext_on_pairs (fun Y : Eᴹᵒᵖ => P.rightBy Y.unmop)
      (fun Y : Eᴹᵒᵖ => P.rightBy Y.unmop) (P.underlying_rightExact (J)) (P.underlying_rightExact H) t
      (fun Y p => (right_iff a.app t eq Y.unmop p.1 p.2).mpr (a.right Y.unmop p.1 p.2))
  let f : (P.endEmbedding.obj (J)).unmop ⟶ (P.endEmbedding.obj H).unmop := ⟨t,l,j⟩
  obtain ⟨b,hb⟩ := P.endEmbedding.map_surjective f.mop
  refine ⟨b, fun x y => ?_⟩
  change (P.endEmbedding.map b).unmop.hom.app (A x y) = _
  rw [hb]
  exact eq x y

/-- Restrict a bimodule transformation to a balanced family on exterior pairs. -/
def restrict (b : (J) ⟶ H) : EndFamily T F G H := by
  let i := (d).exteriorIso (h₀)
  let t := (P.endEmbedding.map b).unmop
  let p := i.inv ≫ ((B).restrict P.carrier).map t.hom
  let r (x : M.carrier) (y : N.carrier) := p.hom.app (x,y)
  have e (x : M.carrier) (y : N.carrier) :
      t.hom.app (A x y) = (endTensorApp T F G x y).hom ≫ r x y := by
    change _ = (endTensorApp T F G x y).hom ≫ (endTensorApp T F G x y).inv ≫ t.hom.app _
    rw [Iso.hom_inv_id_assoc]
  exact ⟨p, fun X x y => (left_iff r t.hom e X x y).mp (t.left X _),
    fun Y x y => (right_iff r t.hom e Y x y).mp (t.right (mop Y) _)⟩

theorem restrict_app (b : (J) ⟶ H) (x : M.carrier) (y : N.carrier) :
    (restrict (T := T) (F := F) (G := G) b).app x y =
      (endTensorApp T F G x y).inv ≫ (P.underlying.map b).app (A x y) := rfl

end EndFamily
end CatLib.FiniteBimoduleCategory
