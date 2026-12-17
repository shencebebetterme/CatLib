/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:39:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldConjugation
public import CatLib.HopfAlgebra.Quantum.RMonodromyAntipode

/-! # The inverse Drinfeld element in the flipped inverse convention -/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorLeg TensorProduct HopfAlgebra QuasiBialgebra TwistedBy
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
local notation "T" => q.antipode_bijective.inverse.toLinearMap
theorem drinfeldUnit_inv_inverseFlippedR : (q.drinfeldUnit⁻¹).val =
    contract (T) LinearMap.id ((σ) (q.R⁻¹).val) := by
  rw [q.drinfeldUnit_inv_val, ← q.antipode_first_R]
  have cycle (z : H ⊗[k] H) :
      contract (T) LinearMap.id ((σ) ((S).rTensor H (TensorProduct.map (S) (S) z))) =
        contract LinearMap.id ((S) ∘ₗ (S)) ((σ) z) := by
    induction z with
    | tmul a b => simp [contract, q.antipode_bijective.inverse_antipode]
    | add x y hx hy => simp only [map_add, hx,hy]
  simpa only [q.antipodes_R] using (cycle q.R.val).symm
theorem drinfeld_pivot_central (p : Hˣ) (hp : ∀ x : H, S (S x) = p.val * x * p.inv) :
    ((q.drinfeldUnit⁻¹ * p : Hˣ) : H) ∈ Set.center H := by
  rw [Semigroup.mem_center_iff]
  intro x
  have hh := (q.antipode_sq_conjugate x).symm.trans (hp x)
  have he := congrArg (fun a : H ↦ q.drinfeldUnit.inv * a * p.val) hh
  simpa [mul_assoc] using he
end CatLib.QuasitriangularStructure
