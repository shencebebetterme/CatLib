/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:06:16 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Compatible
public import CatLib.HopfAlgebra.FiniteComodule

/-! # Braided Hopf algebra laws on an arbitrary Yetter–Drinfeld module

For a left action and a left coaction the crossing in the tensor product algebra
is `x ⊗ y ↦ ∑ (x₋₁ • y) ⊗ x₀`. This is the crossing in Radford's bosonization
convention. Its formula uses the given antipode only through Yetter–Drinfeld
compatibility. The algebraic laws below make sense in arbitrary dimensions
and do not require the crossing to have an inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct

universe u v w
variable (k : Type u) (K : Type v) [Field k] [Ring K] [HopfAlgebra k K]

section Tensor
variable {V : Type w} [AddCommGroup V] [Module k V]

/-- The tensor coaction on two copies of V multiplies their coefficients in order. -/
def diagonalCoaction (δ : V →ₗ[k] K ⊗[k] V) : V ⊗[k] V →ₗ[k] K ⊗[k] (V ⊗[k] V) :=
  (TensorProduct.assoc k K V V).toLinearMap ∘ₗ
    (TensorProduct.lift (rightMul k K V).flip).rTensor V ∘ₗ
    (TensorProduct.assoc k (K ⊗[k] V) K V).symm.toLinearMap ∘ₗ TensorProduct.map δ δ

/-- Apply the coaction coefficient of x to y and retain the vector part of x. -/
def crossingOnVectors (δ : V →ₗ[k] K ⊗[k] V) (ρ : K →ₐ[k] Module.End k V)
    (x y : V) : V ⊗[k] V :=
  TensorProduct.map (ρ.toLinearMap.flip y) LinearMap.id (δ x)

end Tensor

variable (V : Type w) [Ring V] [Algebra k V] [Coalgebra k V]

/-- A braided Hopf algebra over K in left-left Yetter–Drinfeld coordinates (EGNO §8.25).

The algebra and ordinary coalgebra on V are explicit parameters. The action and
coaction make every structure map equivariant and colinear. The multiplicativity
axiom inserts the canonical crossing between the middle factors of the coproducts.
Coproduct expansions quantify over all presentations in the carrier universe.
-/
structure BraidedHopfAlgebra where
  /-- Left module structure. -/
  action : K →ₐ[k] Module.End k V
  /-- Left comodule structure. -/
  coaction : LeftCoaction k K V
  compatible : Compatible k K coaction.coact action
  action_one (h : K) : action h 1 = counit (R := k) h • (1 : V)
  action_mul (h : K) {ι : Type v} (r : Coalgebra.Repr k h ι) (x y : V) :
    action h (x * y) = ∑ n ∈ r.index, action (r.left n) x * action (r.right n) y
  coaction_one : coaction.coact 1 = 1
  coaction_mul (x y : V) : coaction.coact (x * y) = coaction.coact x * coaction.coact y
  counit_action (h : K) (x : V) : counit (R := k) (action h x) = counit h * counit x
  counit_colinear (x : V) : (counit (R := k)).lTensor K (coaction.coact x) = (1 : K) ⊗ₜ[k] counit x
  comul_action (h : K) {ι : Type v} (r : Coalgebra.Repr k h ι) (x : V) :
    comul (R := k) (action h x) = ∑ n ∈ r.index,
      TensorProduct.map (action (r.left n)) (action (r.right n)) (comul x)
  comul_colinear (x : V) :
    diagonalCoaction k K coaction.coact (comul x) = (comul (R := k)).lTensor K (coaction.coact x)
  counit_one : counit (R := k) (1 : V) = 1
  counit_mul (x y : V) : counit (R := k) (x * y) = counit x * counit y
  comul_one : comul (R := k) (1 : V) = (1 : V) ⊗ₜ[k] (1 : V)
  comul_mul (x y : V) {ι κ : Type w} (r : Coalgebra.Repr k x ι) (s : Coalgebra.Repr k y κ) :
    comul (R := k) (x * y) = ∑ m ∈ r.index, ∑ n ∈ s.index,
      TensorProduct.map (LinearMap.mulLeft k (r.left m)) (LinearMap.mulRight k (s.right n))
        (crossingOnVectors k K coaction.coact action (r.right m) (s.left n))
  /-- Convolution inverse to the identity, as a morphism of Yetter–Drinfeld modules. -/
  antipode : V →ₗ[k] V
  antipode_action (h : K) (x : V) : antipode (action h x) = action h (antipode x)
  antipode_colinear (x : V) : coaction.coact (antipode x) = antipode.lTensor K (coaction.coact x)
  id_mul_antipode : toConv LinearMap.id * toConv antipode = 1
  antipode_mul_id : toConv antipode * toConv LinearMap.id = 1

end CatLib.YetterDrinfeld

