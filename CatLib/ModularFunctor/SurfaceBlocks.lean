/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Surface blocks, sewing and mapping class group relations (§§4.4, 5.1, 5.3, 5.5) -/

@[expose] public section

namespace CatLib.ModularFunctor

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
open scoped TensorProduct DirectSum

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The block of a genus-`g` surface with ordered boundary labels `labels`, for a chosen
handle object `H`. Each handle contributes a copy of `H` before the boundary labels.
The right-associated tensor product ends in the tensor unit (Corollary 5.5.4). -/
def surfaceBlock (H : C) (g : ℕ) (labels : List C) : Type v :=
  𝟙_ C ⟶ (List.replicate g H ++ labels).foldr (· ⊗ ·) (𝟙_ C)

/-- Moving the left dual label at infinity to the source identifies the genus-zero
block with morphisms from the corresponding outgoing label (BK Remark 6.4.5). -/
def blockWithDualAtInfinity (W Y : C) [HasLeftDual W] :
    (𝟙_ C ⟶ (ᘁW) ⊗ Y) ≃ (W ⟶ Y) :=
  (tensorLeftHomEquiv (𝟙_ C) (ᘁW) W Y).symm.trans (ρ_ W).homFromEquiv

/-- In the separating sewing of Example 5.4.2, `A i` and `B i` are the two component
blocks with paired labels along the cut. A gluing equivalence `sew` to the uncut block
`W` expresses its dimension as a sum of products, one product per simple label. -/
theorem sewing_finrank {k I W : Type*} [Field k] [Fintype I]
    (A B : I → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, Module.Finite k (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    [∀ i, Module.Finite k (B i)] [AddCommGroup W] [Module k W]
    (sew : (⨁ i, A i ⊗[k] B i) ≃ₗ[k] W) :
    Module.finrank k W = ∑ i, Module.finrank k (A i) * Module.finrank k (B i) := by
  rw [← sew.finrank_eq, Module.finrank_directSum]
  simp only [Module.finrank_tensorProduct]

/-- In any group, the defining cubic relation on `s,t` for the once-holed torus
implies that `s²` commutes with `t` (Examples 5.1.5 and 5.2.9). -/
theorem square_commutes_of_torus_relation {G : Type*} [Group G] (s t : G)
    (cubic : (s * t) ^ 3 = s ^ 2) : Commute (s ^ 2) t := by
  have withProduct : Commute (s ^ 2) (s * t) :=
    cubic ▸ (Commute.refl (s * t)).pow_left 3
  have withS : Commute (s ^ 2) s := (Commute.refl s).pow_left 2
  apply mul_left_cancel (a := s)
  calc
    s * (s ^ 2 * t) = (s ^ 2) * (s * t) := by rw [← mul_assoc, ← withS.eq, mul_assoc]
    _ = (s * t) * s ^ 2 := withProduct.eq
    _ = s * (t * s ^ 2) := mul_assoc _ _ _

/-- For the integer extension `E` of the mapping class group `G`, choose lifts `σ`.
If the positive central generator acts by `κ` under `ρ`, the operator of a lifted
product differs from the product of the two lifted operators by an integer power of
`κ`. In §5.7 the target `A` is an automorphism group and `κ` acts by a scalar. -/
theorem liftedProduct_centralCharge {G Ĝ A : Type*} [Group G] [Group Ĝ] [Group A]
    (E : GroupExtension (Multiplicative ℤ) Ĝ G) (σ : E.Section)
    (ρ : Ĝ →* A) (κ : A) (charge : ρ (E.inl (.ofAdd 1)) = κ) (g h : G) :
    ∃ m : ℤ, ρ (σ (g * h)) = κ ^ m * ρ (σ g) * ρ (σ h) := by
  obtain ⟨n, lifts⟩ := σ.exists_mul_eq_inl_mul_mul g h
  have positive : (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd = n := by
    apply Multiplicative.toAdd.injective
    simp
  have kernelAction : ρ (E.inl n) = κ ^ n.toAdd := by
    calc
      ρ (E.inl n) = ρ (E.inl ((Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd)) := by rw [positive]
      _ = κ ^ n.toAdd := by rw [map_zpow, map_zpow, charge]
  exact ⟨n.toAdd, by rw [lifts, map_mul, map_mul, kernelAction]⟩

end CatLib.ModularFunctor
