/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:39:35 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Monoidal
public import CatLib.HopfAlgebra.ComoduleTensor.DualMonoidal

/-! # The opposite convolution dual and the relative center

The product is the transpose of the reversed coproduct of the Hopf
algebra. The coproduct is the transpose of ordinary multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)

open WithConv QuantumDouble
open scoped RingTheory.LinearMap

/-- The algebra denoted by `(H*)ᵒᵖ` in FGS, with its unreversed coproduct. -/
abbrev ReverseDual (k H : Type u) [Field k] [Ring H] [Algebra k H] :=
  WithConv (Module.Dual k (Coopposite H))

local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)

omit [FiniteDimensional k H] in
theorem reverse_mul (f g : D) (x : H) :
    (show A from (show A from f) * (show A from g)).ofConv (Coopposite.of x) =
      (g * f).ofConv x := by
  change ((show A from f) * (show A from g)).ofConv _ = _
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  change LinearMap.mul' k k (TensorProduct.map f.ofConv g.ofConv
    (TensorProduct.comm k H H (Coalgebra.comul (R := k) x))) =
      LinearMap.mul' k k (TensorProduct.map g.ofConv f.ofConv (Coalgebra.comul (R := k) x))
  generalize Coalgebra.comul (R := k) x = t
  induction t with
  | tmul a b =>
    change f.ofConv b * g.ofConv a = g.ofConv a * f.ofConv b
    exact mul_comm _ _
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Identify the opposite algebra without any basis choice. -/
def oppositeEquiv : (D)ᵐᵒᵖ ≃ₐ[k] A :=
  AlgEquiv.ofLinearEquiv (show (D)ᵐᵒᵖ ≃ₗ[k] A from (MulOpposite.opLinearEquiv k).symm) rfl
    (fun f g => WithConv.ext (LinearMap.ext fun h => (reverse_mul k H f.unop g.unop h).symm))

local instance hopfCop : HopfAlgebra k (Coopposite H) :=
  Coopposite.hopfAlgebra (finite_antipode_bijective k H)
attribute [local instance] dualHopfAlgebra

/-- The dual coproduct pairs against the product in its original order. -/
theorem reverse_comul (f : A) (x y : H) :
    dualPair k (Coopposite H) (Coalgebra.comul (R := k) f)
      (Coopposite.of x ⊗ₜ[k] Coopposite.of y) = f.ofConv (Coopposite.of (x * y)) := by
  rw [dual_comul, dualComul_apply]
  rfl

/-- FGS Lemma 5.1(1), with both sides given their usual tensor products. -/
def moduleEquivalence : FiniteModuleRep k (A) ≌ Z :=
  (representationEquivalence k (Coopposite H)).symm.trans (equivalence k H)

instance : (moduleEquivalence k H).functor.Additive := by
  change ((representationEquivalence k (Coopposite H)).inverse ⋙ (equivalence k H).functor).Additive
  infer_instance

instance : (moduleEquivalence k H).functor.Linear k := by
  change ((representationEquivalence k (Coopposite H)).inverse ⋙ (equivalence k H).functor).Linear k
  infer_instance

instance : (moduleEquivalence k H).functor.Monoidal := by
  unfold moduleEquivalence
  infer_instance

instance : (moduleEquivalence k H).inverse.Monoidal := by
  unfold moduleEquivalence
  infer_instance

instance moduleEquivalence_isMonoidal : (moduleEquivalence k H).IsMonoidal := by
  unfold moduleEquivalence
  infer_instance

end CatLib.DavydovYetter.Hopf
