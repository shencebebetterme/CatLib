/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:21:03 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalInjection
public import CatLib.TensorCategory.Tannaka.GroupLikes
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Finite-type subalgebras stable under the coproduct

For each element, transpose the finite quotient of the dual algebra constructed
for EGNO 1.13.8. Its image is a finite-dimensional subcoalgebra, and adjoining
a basis of that image gives a finite-type algebra stable under comultiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfReduction
open Module WithConv Coradical FiniteDual
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {H : Type*} [CommRing H] [Bialgebra k H]
local notation "D" => WithConv (Dual k H)

private theorem dual_ext {x y : H} (h : ∀ a : D, a x = a y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [map_sub]
  exact sub_eq_zero.mpr (h (toConv f))

/-- The dual of a finite evaluation quotient maps back into the original
coalgebra. Its image contains the chosen element. -/
private theorem exists_image (x : H) :
    let Q := D ⧸ evaluationIdeal k x
    let q : D →ₐ[k] Q := Ideal.Quotient.mkₐ k _
    ∃ j : Dual k Q →ₗ[k] H, x ∈ j.range ∧ ∀ f (a : D), a.ofConv (j f) = f (q a) := by
  intro Q q
  have repr (f : Dual k Q) : ∃ v : H, ∀ a : D, a.ofConv v = f (q a) := by
    apply exists_eval k x (f.comp q.toLinearMap)
    intro a ha
    change f (Ideal.Quotient.mk (evaluationIdeal k x) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  choose v hv using repr
  let j : Dual k Q →ₗ[k] H :=
    { toFun := v
      map_add' f g := dual_ext k fun a => by rw [hv, map_add, hv, hv]; rfl
      map_smul' r f := dual_ext k fun a => by rw [hv, map_smul, hv]; rfl }
  let ev := (LinearMap.applyₗ (R := k) x).comp (WithConv.linearEquiv k (Dual k H)).toLinearMap
  let p : Dual k Q := ((evaluationIdeal k x).restrictScalars k).liftQ ev
    (fun a ha => eval_zero k (x := x) (a := a) ha)
  exact ⟨j, ⟨p, dual_ext k fun a => hv p a⟩, hv⟩

/-- Every element belongs to a finite-type subalgebra whose coproduct takes
values in the tensor square of that subalgebra. -/
theorem exists_stable_finiteType (x : H) :
    ∃ B : Subalgebra k H, Algebra.FiniteType k B ∧ x ∈ B ∧ ∀ y : B,
      Coalgebra.comul (R := k) y.val ∈ (Algebra.TensorProduct.map B.val B.val).range := by
  let Q := D ⧸ evaluationIdeal k x
  let q : D →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  have : FiniteDimensional k Q := finite_quotient k x
  obtain ⟨j, hj, pair_j⟩ := exists_image k x
  let b := Module.finBasis k (Dual k Q)
  let B := Algebra.adjoin k (Set.range fun i => j (b i))
  have mem (φ : Dual k Q) : j φ ∈ B := by
    rw [← b.sum_repr φ, map_sum]
    exact B.sum_mem fun i _ => by
      rw [map_smul]
      apply B.smul_mem
      apply Algebra.subset_adjoin
      exact ⟨i, rfl⟩
  obtain ⟨φ, hφ⟩ := hj
  refine ⟨B, Algebra.FiniteType.adjoin_of_finite (Set.finite_range _), hφ ▸ mem φ, ?_⟩
  let L := Algebra.TensorProduct.map B.val B.val
  let C := L.range.comap (Bialgebra.comulAlgHom k H)
  suffices h : B ≤ C from fun y => h y.prop
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  let e := TensorProduct.dualDistribEquiv k Q Q
  let t := e.symm ((b i).comp (LinearMap.mul' k Q))
  let u : Dual k Q →ₗ[k] B := j.codRestrict B.toSubmodule mem
  refine ⟨TensorProduct.map u u t, ?_⟩
  change TensorProduct.map B.val.toLinearMap B.val.toLinearMap (TensorProduct.map u u t) =
    Coalgebra.comul (j (b i))
  rw [TensorProduct.map_map]
  apply FiniteDual.tensor_ext (fun a : D => a.ofConv) (fun a : D => a.ofConv)
    (fun _ _ => dual_ext k) (fun _ _ => dual_ext k)
  intro a c
  have eq (z : Dual k Q ⊗[k] Dual k Q) :
      pair a.ofConv c.ofConv (TensorProduct.map j j z) =
        e z (q a ⊗ₜ[k] q c) := by
    induction z with
    | tmul f g => simp [e, pair_j, q, mul_comm]; rfl
    | add z w hz hw => simp [hz, hw]
  change pair a.ofConv c.ofConv (TensorProduct.map j j t) = _
  rw [eq, ← Tannaka.pair_mul, pair_j]
  dsimp only [t]
  rw [e.apply_symm_apply]
  change b i (q a * q c) = b i (q (a * c))
  rw [map_mul q]

end CatLib.HopfReduction
