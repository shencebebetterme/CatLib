/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:35:55 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.Compatible
import CatLib.HopfAlgebra.QuantumDouble.Yetter

/-! The two forms of EGNO (7.48), and their application to §7.14. -/

noncomputable section

open CatLib CatLib.YetterDrinfeld Coalgebra HopfAlgebra
open scoped TensorProduct

section
variable (k K V : Type*) [Field k] [Ring K] [HopfAlgebra k K] [AddCommGroup V] [Module k V]
    (δ : V →ₗ[k] K ⊗[k] V) (ρ : K →ₐ[k] Module.End k V)

example (hc : Compatible k K δ ρ) (a : K) (z : V) {ι : Type*} (r : Coalgebra.Repr k a ι) :
    ∑ i ∈ r.index, TensorProduct.map (LinearMap.mulRight k (r.right i)) LinearMap.id
      (δ (ρ (r.left i) z)) = ∑ i ∈ r.index,
      TensorProduct.map (LinearMap.mulLeft k (r.left i)) (ρ (r.right i)) (δ z) := by
  rw [← lhs_apply k K δ ρ z a r, ← rhs_apply k K δ ρ z a r, (compatible_iff k K δ ρ).mp hc z]

example (hc : ∀ z, lhs k K δ ρ z = rhs k K δ ρ z)
    (a : K) (z : V) {ι : Type*} {κ : ι → Type*} (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    δ (ρ a z) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (ρ ((s i).right j)) (δ z) :=
  Compatible.apply k K δ ρ ((compatible_iff k K δ ρ).mpr hc) a z r s

end

open CategoryTheory
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H))

example : Compatible k H (QuantumDouble.coaction k H Z) Z.1.ρ := by
  intro a z ι κ r s
  exact QuantumDouble.coaction_action k H Z a z r s

#print axioms CatLib.YetterDrinfeld.rightConv_mul
#print axioms CatLib.YetterDrinfeld.rightConv_one
#print axioms CatLib.YetterDrinfeld.lhs_apply
#print axioms CatLib.YetterDrinfeld.rhs_apply
#print axioms CatLib.YetterDrinfeld.lhs_antipode_apply
#print axioms CatLib.YetterDrinfeld.rhs_antipode_apply
#print axioms CatLib.YetterDrinfeld.compatible_iff
#print axioms CatLib.YetterDrinfeld.Compatible.apply
