/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:12:08 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCyclic
public import CatLib.HopfAlgebra.Quantum.IntegralWeight
public import CatLib.HopfAlgebra.Quantum.WeightCyclic

/-! # Cyclic tensor products of extremal vectors

An intertwiner on a tensor product is determined by its values on a
cyclic vector in either factor and arbitrary vectors in the other.
A highest vector generating under negative divided powers tensored
with a cyclic lowest vector generates the entire product. The proof
uses the coproduct at every order, without dividing by a quantum integer.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] {D : Datum k ι} {X Y Z : WeightModule D}
  {x : X.obj.V} {y : Y.obj.V}

theorem hom_ext_of_cyclic (f g : X ⟶ Y)
    (hx : ∀ u : X.obj.V, ∃ a, X.obj.ρ a x = u)
    (h : f.val.hom.hom x = g.val.hom.hom x) : f = g := by
  apply hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  obtain ⟨a,rfl⟩ := hx u
  rw [f.val.comm, g.val.comm, h]

variable [CharZero k]

theorem tensor_hom_ext_left (f g : X ⊗ Y ⟶ Z)
    (hx : ∀ u : X.obj.V, ∃ a, X.obj.ρ a x = u)
    (h : ∀ v : Y.obj.V, f.val.hom.hom (x ⊗ₜ[k] v) = g.val.hom.hom (x ⊗ₜ[k] v)) :
    f = g :=
  hom_ext (FiniteModuleRep.tensor_hom_ext_left (X := X.obj) (Y := Y.obj) f.val g.val hx h)

theorem tensor_hom_ext_right (f g : X ⊗ Y ⟶ Z)
    (hy : ∀ v : Y.obj.V, ∃ a, Y.obj.ρ a y = v)
    (h : ∀ u : X.obj.V, f.val.hom.hom (u ⊗ₜ[k] y) = g.val.hom.hom (u ⊗ₜ[k] y)) :
    f = g :=
  hom_ext (FiniteModuleRep.tensor_hom_ext_right (X := X.obj) (Y := Y.obj)
    (hasBijectiveAntipode D).2 f.val g.val hy h)

/-- All lowering goes into the first factor when the second vector is lowest. -/
theorem tensor_neg_of_lowest_right (u : X.obj.V)
    (hy : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (i : ι) (n : ℕ) :
    (X ⊗ Y).obj.ρ (dp D .neg i n) (u ⊗ₜ[k] y) =
      X.obj.ρ (dp D .neg i n) u ⊗ₜ[k] y := by
  change (FiniteModuleRep.tensor X.obj Y.obj).ρ _ _ = _
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D .neg i n)) = _
  rw [coproduct_neg, map_sum, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · simp [weight_zero]
  · intro p hp h
    have t := Finset.mem_antidiagonal.mp hp
    have nz : 0 < p.2 := by
      by_contra hn
      exact h (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply,
      FiniteModuleRep.eval_apply, hy i _ nz, tmul_zero, smul_zero]

/-- With a lowest weight vector on the left, the surviving term carries
the inverse torus scalar. -/
theorem tensor_neg_of_lowest_left {b : ι → ℤ} (hw : HasWeight D Y.obj b y)
    (hy : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (u : X.obj.V) (i : ι) (n : ℕ) :
    (Y ⊗ X).obj.ρ (dp D .neg i n) (y ⊗ₜ[k] u) =
      weight (D.param i) (-b i) ^ n • (y ⊗ₜ[k] X.obj.ρ (dp D .neg i n) u) := by
  change (FiniteModuleRep.tensor Y.obj X.obj).ρ _ _ = _
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D .neg i n)) = _
  rw [coproduct_neg, map_sum, Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · simp only [Nat.cast_zero, neg_zero, zero_mul, weight_zero, one_smul, dp_zero, mul_one,
      TensorProduct.map_tmul, FiniteModuleRep.eval_apply, eigen_pow _ (hw.torusInv_apply i) n,
      smul_tmul']
  · intro p hp h
    have t := Finset.mem_antidiagonal.mp hp
    have nz : 0 < p.1 := by
      by_contra hn
      exact h (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, map_mul,
      Module.End.mul_apply, hy i _ nz, map_zero, zero_tmul, smul_zero]

omit [CharZero k] in
private theorem negative_induction
    (hx : ∀ u : X.obj.V, ∃ a ∈ rootPart D .neg, X.obj.ρ a x = u)
    {P : X.obj.V → Prop} (base : P x)
    (smul : ∀ (c : k) v, P v → P (c • v)) (add : ∀ v w, P v → P w → P (v+w))
    (lower : ∀ i n v, P v → P (X.obj.ρ (dp D .neg i n) v)) (u : X.obj.V) : P u := by
  obtain ⟨a,ha,rfl⟩ := hx u
  refine rootPart_induction D .neg (P := fun r => P (X.obj.ρ r x)) ha ?_ ?_ ?_ ?_
  · simpa only [map_one, Module.End.one_apply] using base
  · intro c a h
    rw [map_smul, LinearMap.smul_apply]
    exact smul _ _ h
  · intro a b h g
    rw [map_add, LinearMap.add_apply]
    exact add _ _ h g
  · intro i n a h
    rw [map_mul, Module.End.mul_apply]
    exact lower _ _ _ h

omit [CharZero k] in
private theorem orbit_stable (a : Specialized D) (u : X.obj.V)
    (hu : u ∈ LinearMap.range (X.obj.eval x)) :
    X.obj.ρ a u ∈ LinearMap.range (X.obj.eval x) := by
  obtain ⟨r,rfl⟩ := hu
  exact ⟨a*r, by rw [FiniteModuleRep.eval_apply, map_mul]; rfl⟩

/-- A generator under negative divided powers and an arbitrary cyclic
vector killed by all lowering operators generate their tensor product. -/
theorem tensor_cyclic_of_negative
    (hx : ∀ u : X.obj.V, ∃ a ∈ rootPart D .neg, X.obj.ρ a x = u)
    (hy : ∀ v : Y.obj.V, ∃ a, Y.obj.ρ a y = v)
    (lo : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (z : (X ⊗ Y).obj.V) :
    ∃ a, (X ⊗ Y).obj.ρ a (x ⊗ₜ[k] y) = z := by
  let U := LinearMap.range ((X ⊗ Y).obj.eval (x ⊗ₜ[k] y))
  have stable : ∀ a u, u ∈ U → (X ⊗ Y).obj.ρ a u ∈ U := orbit_stable (X := X ⊗ Y)
  refine FiniteModuleRep.tensor_generated_right (X := X.obj) (Y := Y.obj)
    U stable (hasBijectiveAntipode D).2 hy ?_ z
  refine negative_induction hx (P := fun u => u ⊗ₜ[k] y ∈ U) ?_ ?_ ?_ ?_
  · exact ⟨1, by simp⟩
  · intro c u hu
    rw [← smul_tmul']
    exact U.smul_mem c hu
  · intro u v hu hv
    rw [add_tmul]
    exact U.add_mem hu hv
  · intro i n u hu
    rw [← tensor_neg_of_lowest_right (X := X) (Y := Y) u lo]
    exact stable _ _ hu

/-- Reversing the order requires only that the lowest vector be a
torus eigenvector, since this removes the inverse torus scalar. -/
theorem tensor_cyclic_of_negative_rev {b : ι → ℤ}
    (hx : ∀ u : X.obj.V, ∃ a ∈ rootPart D .neg, X.obj.ρ a x = u)
    (hy : ∀ v : Y.obj.V, ∃ a, Y.obj.ρ a y = v)
    (hw : HasWeight D Y.obj b y)
    (lo : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (z : (Y ⊗ X).obj.V) :
    ∃ a, (Y ⊗ X).obj.ρ a (y ⊗ₜ[k] x) = z := by
  let U := LinearMap.range ((Y ⊗ X).obj.eval (y ⊗ₜ[k] x))
  have stable : ∀ a u, u ∈ U → (Y ⊗ X).obj.ρ a u ∈ U := orbit_stable (X := Y ⊗ X)
  refine FiniteModuleRep.tensor_generated_left (X := Y.obj) (Y := X.obj) U stable hy ?_ z
  refine negative_induction hx (P := fun u => y ⊗ₜ[k] u ∈ U) ?_ ?_ ?_ ?_
  · exact ⟨1, by simp⟩
  · intro c u hu
    rw [tmul_smul]
    exact U.smul_mem c hu
  · intro u v hu hv
    rw [tmul_add]
    exact U.add_mem hu hv
  · intro i n u hu
    have e := stable (dp D .neg i n) (y ⊗ₜ[k] u) hu
    rw [tensor_neg_of_lowest_left (X := X) (Y := Y) hw lo] at e
    exact (U.smul_mem_iff (pow_ne_zero n (show weight (D.param i) (-b i) ≠ 0 from
      Units.ne_zero _))).mp e

omit [CharZero k] in
private theorem cyclic_negative {a : ι → ℕ} (hi : BoundedHighest D a X.obj x)
    (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    (hx : ∀ u : X.obj.V, ∃ r, X.obj.ρ r x = u) (u : X.obj.V) :
    ∃ r ∈ rootPart D .neg, X.obj.ρ r x = u := by
  obtain ⟨r,rfl⟩ := hx u
  exact hi.negative_action _ _ ha r

theorem tensor_cyclic_highest_lowest {a : ι → ℕ} (hi : BoundedHighest D a X.obj x)
    (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    (hx : ∀ u : X.obj.V, ∃ r, X.obj.ρ r x = u)
    (hy : ∀ v : Y.obj.V, ∃ r, Y.obj.ρ r y = v)
    (lo : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (z : (X ⊗ Y).obj.V) :
    ∃ r, (X ⊗ Y).obj.ρ r (x ⊗ₜ[k] y) = z :=
  tensor_cyclic_of_negative (cyclic_negative hi ha hx) hy lo z

theorem tensor_cyclic_lowest_highest {a : ι → ℕ} {b : ι → ℤ}
    (hi : BoundedHighest D a X.obj x) (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    (hx : ∀ u : X.obj.V, ∃ r, X.obj.ρ r x = u)
    (hy : ∀ v : Y.obj.V, ∃ r, Y.obj.ρ r y = v)
    (hw : HasWeight D Y.obj b y)
    (lo : ∀ i n, 0 < n → Y.obj.ρ (dp D .neg i n) y = 0) (z : (Y ⊗ X).obj.V) :
    ∃ r, (Y ⊗ X).obj.ρ r (y ⊗ₜ[k] x) = z :=
  tensor_cyclic_of_negative_rev (cyclic_negative hi ha hx) hy hw lo z

end CatLib.QuantumGroup.Lusztig.WeightModule
