/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:46:46 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DualAction
public import CatLib.TensorCategory.DavydovYetter.Hopf.Counit

/-! # The coregular dual action, GHS Lemma 4.10

For any Sweedler expansion the action of `f` sends `g` to the function
`h ↦ ∑ f(S(h₁) h₃) g(h₂)`. This is the action obtained from the actual
central structure on the coregular representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open Module QuantumDouble WithConv HopfAlgebra
open scoped RingTheory.LinearMap
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local notation "J" => 𝟙_ (RelativeCenter (forgetFinite k H))
local notation "D" => Module.Dual k H
local notation "Q" => coregular k H
local notation "I" => toConv (LinearMap.id : H →ₗ[k] H)
local notation "S" => toConv (antipode k (A := H))
local notation "A" => ReverseDual k H
local notation "K" => RelativeCenter.push (forgetFinite k H)

omit [FiniteDimensional k H] in
/-- Evaluation of the contraction of a tensor of the regular and coregular modules. -/
theorem contract_eval (g : D) (t : H ⊗[k] (D)) (h : H) :
    contractLeft (D) g t h = g ((evaluate k H t).ofConv h) := by
  induction t with
  | tmul x p =>
    rw [contractLeft_tmul, evaluate_tmul, map_smul]
    exact mul_comm _ _
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply, hs, ht]
    exact (map_add g _ _).symm

/-- The algebra action on the coregular coefficient of the identity functor. -/
def betaCoregular : A →ₐ[k] Module.End k (D) :=
  dualAction k H ((K).obj (Q))

theorem betaCoregular_convolution (f : A) (g : D) (h : H) :
    betaCoregular k H f g h = f.ofConv (Coopposite.of (((S) * scalar k H g * (I)).ofConv h)) := by
  rw [← coaction_convolution]
  refine Eq.trans ?_ (contract_eval k H f.ofConv (QuantumDouble.coaction k H (Q) g) h)
  exact congrArg (fun p : D => p h) (dualAction_apply k H ((K).obj (Q)) f g)

variable {ι : Type*} {κ : ι → Type*}

/-- GHS (4.25) in arbitrary characteristic, independently of a basis. -/
theorem betaCoregular_apply (f : A) (g : D) (h : H) (r : Coalgebra.Repr k h ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    betaCoregular k H f g h =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        f.ofConv (Coopposite.of (antipode k ((s i).left j) * r.right i)) * g ((s i).right j) := by
  rw [betaCoregular_convolution, r.convMul_apply]
  let φ : D := f.ofConv
  change φ (∑ i ∈ r.index, ((S) * scalar k H g).ofConv (r.left i) * r.right i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(s i).convMul_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change φ (antipode k ((s i).left j) * algebraMap k H (g ((s i).right j)) * r.right i) =
    φ (antipode k ((s i).left j) * r.right i) * g ((s i).right j)
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
    map_smul, smul_eq_mul, mul_comm]

end CatLib.DavydovYetter.Hopf
