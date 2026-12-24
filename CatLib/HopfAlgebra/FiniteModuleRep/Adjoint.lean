/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:38:17 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.CompatibleConvolution
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # The adjoint action with a coefficient module

The regular representation on the first factor and the given module
carry the diagonal action. It commutes with right multiplication in the
regular factor. Restricting these two actions along the coproduct gives
the adjoint action of FGS §5.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "R₀" => rightMul k H

variable (W : FiniteModuleRep k H)

/-- Right multiplication through the antipode in the first factor. -/
def rightAntipode : H →ₐ[k] Module.End k (H ⊗[k] W.V) :=
  AlgHom.ofLinearMap (R₀ W.V ∘ₗ antipode k)
    (by apply LinearMap.ext; intro z; rw [LinearMap.comp_apply, antipode_one, rightMul_one]; rfl)
    (by
      intro a b
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply, antipode_mul_antidistrib, ← rightMul_rightMul]
      rfl)

theorem regular_comm (a b : H) (t : H ⊗[k] W.V) :
    (tensor (L) W).ρ a (R₀ W.V b t) = R₀ W.V b ((tensor (L) W).ρ a t) :=
  ((tensorMap ((QuantumDouble.regularHomEquiv k H (L)).symm b) (𝟙 W)).comm a t).symm

def adjointTensor : H ⊗[k] H →ₐ[k] Module.End k (H ⊗[k] W.V) :=
  Algebra.TensorProduct.lift (tensor (L) W).ρ (rightAntipode k H W)
    (fun a b => LinearMap.ext (regular_comm k H W a (antipode k b)))

/-- `h · (t ⊗ w) = ∑ h₁ t S(h₃) ⊗ h₂ w`. -/
def adjoint : C where
  V := (tensor (L) W).V
  finite := (tensor (L) W).finite
  ρ := (adjointTensor k H W).comp (Bialgebra.comulAlgHom k H)

variable {ι : Type*} {κ : ι → Type*}

theorem adjoint_apply (h : H) (r : Coalgebra.Repr k h ι) (t : H ⊗[k] W.V) :
    (adjoint k H W).ρ h t =
      ∑ i ∈ r.index, R₀ W.V (antipode k (r.right i)) ((tensor (L) W).ρ (r.left i) t) := by
  change adjointTensor k H W (comul (R := k) h) t = _
  rw [← r.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjointTensor, Algebra.TensorProduct.lift_tmul]
  exact regular_comm k H W _ _ _

theorem adjoint_tmul (h : H) (r : Coalgebra.Repr k h ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) (x : H) (w : W.V) :
    (adjoint k H W).ρ h (x ⊗ₜ[k] w) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        ((s i).left j * x * antipode k (r.right i)) ⊗ₜ[k] W.ρ ((s i).right j) w := by
  rw [adjoint_apply k H W h r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_ρ_apply_tmul, ← (s i).eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Equivariance into the adjoint action is equivalent to an identity
without antipodes, even when the source and target modules differ. -/
theorem adjoint_comm_iff (X : C) (p : X.V →ₗ[k] H ⊗[k] W.V) :
    (∀ h x, p (X.ρ h x) = (adjoint k H W).ρ h (p x)) ↔
      ∀ (x : X.V), rightConv k H (p ∘ₗ X.eval x) (toConv LinearMap.id) =
        (tensor (L) W).eval (p x) := by
  have e (h : H) (x : X.V) : (adjoint k H W).ρ h (p x) =
      rightConv k H ((tensor (L) W).eval (p x)) (toConv (antipode k)) h := by
    rw [adjoint_apply k H W h (ℛ k h), rightConv_apply k H _ _ h (ℛ k h)]
    rfl
  constructor
  · intro hp x
    have d : p ∘ₗ X.eval x =
        rightConv k H ((tensor (L) W).eval (p x)) (toConv (antipode k)) :=
      LinearMap.ext fun h => (hp h x).trans (e h x)
    rw [d, rightConv_mul, LinearMap.antipode_mul_id, rightConv_one]
  · intro hp h x
    rw [e, ← hp x, rightConv_mul, LinearMap.id_mul_antipode, rightConv_one]
    rfl

theorem adjoint_comm (X : C) (p : X ⟶ adjoint k H W) (x : X.V) (h : H)
    (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, R₀ W.V (r.right i) (p.hom.hom (X.ρ (r.left i) x)) =
      (tensor (L) W).ρ h (p.hom.hom x) := by
  have e := LinearMap.congr_fun ((adjoint_comm_iff k H W X p.hom.hom).mp p.comm x) h
  rw [rightConv_apply k H _ _ h r] at e
  exact e

end CatLib.FiniteModuleRep
