/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:06:38 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Restriction and tensor products of projective representations -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open CategoryTheory
open scoped TensorProduct

universe u
variable {k : Type u} [Field k] {G H : Type*} [Group G] [Group H]
  {α β γ : G → G → kˣ}

/-- Pull back both the operators and their multiplier along a group homomorphism. -/
def pullback (X : ProjectiveRep α) (f : H →* G) :
    ProjectiveRep (fun g h => α (f g) (f h)) where
  V := X.V
  ρ g := X.ρ (f g)
  ρ_one := by rw [map_one, X.ρ_one]
  ρ_mul g h := by rw [map_mul, X.ρ_mul]

/-- The diagonal action has multiplier `α g h * β g h`. Specifying an
equal multiplier keeps both the tensor space and the operators literal
when the product contains cancelling factors. -/
def tensorWithFactor (X : ProjectiveRep α) (Y : ProjectiveRep β)
    (hγ : ∀ g h, α g h * β g h = γ g h) : ProjectiveRep γ where
  V := ModuleCat.of k (X.V ⊗[k] Y.V)
  finite := inferInstanceAs (FiniteDimensional k (X.V ⊗[k] Y.V))
  ρ g := TensorProduct.map (X.ρ g) (Y.ρ g)
  ρ_one := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  ρ_mul g h := by
    refine TensorProduct.ext' fun x y => ?_
    change X.ρ g (X.ρ h x) ⊗ₜ[k] Y.ρ g (Y.ρ h y) =
      (γ g h : k) • (X.ρ (g * h) x ⊗ₜ[k] Y.ρ (g * h) y)
    rw [X.ρ_mul_apply, Y.ρ_mul_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, ← Units.val_mul, hγ]

/-- Tensor two projective representations, multiplying their factor sets. -/
def tprod (X : ProjectiveRep α) (Y : ProjectiveRep β) :
    ProjectiveRep (fun g h => α g h * β g h) :=
  X.tensorWithFactor Y (fun _ _ => rfl)

@[simp] theorem tprod_apply (X : ProjectiveRep α) (Y : ProjectiveRep β)
    (g : G) (x : X.V) (y : Y.V) :
    (X.tprod Y).ρ g (x ⊗ₜ[k] y) = X.ρ g x ⊗ₜ[k] Y.ρ g y := rfl

end CatLib.ProjectiveRep
