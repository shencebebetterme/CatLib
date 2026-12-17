/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:26:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorPermutation
public import CatLib.CategoryTheory.Linear.VanishingPowers
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # From vanishing Schur functors to permutation identities

Use the invariant-tensor convention of EGNO 9.11.5. Averaging the
tensor of a vector and the identity endomorphism, then contracting by
a normalized functional, gives a relation with identity coefficient
one. Neither irreducibility nor self-duality is needed for this step.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPermutation
open CategoryTheory MonoidalCategory BraidedCategory Equiv InvolutiveCrossing AlternatingPower
open AdjacentRelations
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X : C} {n : ℕ}
open scoped TensorProduct MonoidAlgebra
variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- The permutation action on the points of the tensor power. -/
abbrev points (X : C) (n : ℕ) (Y : C) :
    Representation k (Perm (Fin n)) (Y ⟶ obj X n) :=
  (tensorCrossing X).onHom (𝟙_ C) k Y n

/-- The diagonal invariant tensors of a representation and a tensor power,
tested on all arrows out of Y. -/
abbrev schurPoints {W : Type*} [AddCommGroup W] [Module k W]
    (π : Representation k (Perm (Fin n)) W) (X Y : C) :=
  (π.tprod (points k X n Y)).invariants

/-- A normalized relation in the kernel of the permutation action.
The natural number n records its degree. -/
def HasRelation (X : C) (n : ℕ) : Prop :=
  ∃ a : k[Perm (Fin n)], a.coeff 1 = 1 ∧ action k X (Equiv.refl _) a = 0

theorem relation_of_zero_schurPoints {W : Type*} [AddCommGroup W] [Module k W]
    [Nontrivial W] (π : Representation k (Perm (Fin n)) W) (X : C)
    (h : ∀ Y : C, ∀ t : schurPoints k π X Y, t = 0) : HasRelation k X n := by
  classical
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hw
  let σ : Representation k (Perm (Fin n)) (W ⊗[k] (obj X n ⟶ obj X n)) := π.tprod (points k X n (obj X n))
  let v := w ⊗ₜ[k] (𝟙 (obj X n))
  let t : schurPoints k π X (obj X n) := ⟨∑ g, σ g v, by
    intro g
    change σ g (∑ i, σ i v) = _
    rw [map_sum]
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl⟩
  let p : W ⊗[k] (obj X n ⟶ obj X n) →ₗ[k] (obj X n ⟶ obj X n) :=
    (TensorProduct.lid k _).toLinearMap.comp
      (TensorProduct.map φ (LinearMap.id : (obj X n ⟶ obj X n) →ₗ[k] _))
  have step (g : Perm (Fin n)) :
      p (σ g v) = φ (π g w) • (permutation X n g).asHom := by
    change φ (π g w) • (𝟙 (obj X n) ≫ (permutation X n g).asHom) = _
    rw [Category.id_comp]
  let r (g : Perm (Fin n)) := MonoidAlgebra.single g (φ (π g w))
  refine ⟨∑ g, r g, ?_, ?_⟩
  · simp [r, Finsupp.single_apply, hφ]
  · have eq : p (∑ g, σ g v) = 0 :=
      (congrArg (fun x => p x.val) (h (obj X n) t)).trans (map_zero p)
    rw [map_sum] at eq
    simp_rw [step] at eq
    apply (End.linearEquiv (R := k) (X := obj X n)).injective
    rw [map_sum,map_sum,map_zero]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans eq
    unfold r
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def,
      map_smul,action_of,map_smul]
    rfl

end CatLib.TensorPermutation
