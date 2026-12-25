/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:06:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Evaluation
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # The centralizer of a generator with finite presentations

The finite-sum form of Davydov, Proposition 1, and its dual.
The target functor of an intertwiner only needs to be additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [Linear k D]

open Opposite
variable (P : C) (H J : C ⥤ D)

omit [Abelian C] [Abelian D] in
theorem extends_of_op (h : Extends (op P) J.op H.op) : Extends P H J := by
  intro a ha
  have e (x : op P ⟶ op P) : J.op.map x ≫ a.op = a.op ≫ H.op.map x :=
    congrArg Quiver.Hom.op (ha x.unop).symm
  obtain ⟨t, ht, unique⟩ := h a.op e
  refine ⟨NatTrans.unop t, congrArg Quiver.Hom.unop ht, ?_⟩
  intro s hs
  exact congrArg NatTrans.unop (unique (NatTrans.op s) (congrArg Quiver.Hom.op hs))

variable [H.Additive] [J.Additive]

theorem extends_finite [Projective P] (p : GeneratesByFiniteSums P) [PreservesFiniteColimits H] :
    Extends P H J :=
  TensorPresentation.existsUnique_natTrans P p

theorem extends_cofinite [Injective P] (p : GeneratesByFiniteSums (op P))
    [PreservesFiniteLimits J] : Extends P H J := by
  let := preservesFiniteColimits_op J
  exact extends_of_op P H J (extends_finite (op P) _ _ p)

/-- Evaluate on a projective generator, using finite sums. -/
def finiteEquiv [Projective P] (p : GeneratesByFiniteSums P) [PreservesFiniteColimits H] :
    End H ≃ₐ[k] commutant k H P :=
  ofExtension k H P (extends_finite P H H p)

/-- Evaluate on an injective cogenerator, using finite products. -/
def cofiniteEquiv [Injective P] (p : GeneratesByFiniteSums (op P)) [PreservesFiniteLimits H] :
    End H ≃ₐ[k] commutant k H P :=
  ofExtension k H P (extends_cofinite P H H p)

end CatLib.Endomorphisms
