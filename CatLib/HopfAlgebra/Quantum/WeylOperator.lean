/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:39:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylSum

/-! # A quantum Weyl operator on finite integrable modules

The rank-one reflection is normalized to send a highest vector of
coordinate `m` to its `m`-th divided lowering. The reverse endpoint has
factor `(-qᵢ⁻¹)^m`. The operator is natural in graded intertwiners and
reflects the entire integral grading. On modules with integral toral
characters it is a linear equivalence, even at a root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} (X : WeightModule D) (i : ι)

/-- The rank-one quantum reflection, assembled from the sum on each degree. -/
def operator : Module.End k X.obj.V :=
  X.p.basis.constr k (fun j =>
    partialSum X i (X.p.degree j i) (X.p.integrable i).choose (X.p.basis j))

variable {X} {x : X.obj.V} {a : ι → ℤ}

private theorem bound (x : X.obj.V) (t : ℕ) (ht : (X.p.integrable i).choose < t) :
    X.obj.ρ (dp D .pos i t) x = 0 := by
  rw [(X.p.integrable i).choose_spec t ht .pos, LinearMap.zero_apply]

/-- A pointwise formula with arbitrary valid truncation, independent of the basis. -/
theorem apply_of_proj (hx : X.p.proj a x = x) {N : ℕ}
    (hN : ∀ t > N, X.obj.ρ (dp D .pos i t) x = 0) :
    operator X i x = partialSum X i (a i) N x := by
  let M := (X.p.integrable i).choose
  have e : operator X i * X.p.proj a = partialSum X i (a i) M * X.p.proj a := by
    apply X.p.basis.ext
    intro j
    rw [Module.End.mul_apply, Module.End.mul_apply, WeightBasis.proj_basis]
    split
    · rw [operator, Basis.constr_basis, ‹X.p.degree j = a›]
    · rw [map_zero, map_zero]
  have h := LinearMap.congr_fun e x
  rw [Module.End.mul_apply, Module.End.mul_apply, hx] at h
  rw [h, ← stabilize (a i) (bound i x) (le_max_left M N), stabilize (a i) hN (le_max_right M N)]

theorem reflected (hx : X.p.proj a x = x) :
    X.p.proj (reflectedDegree D i a) (operator X i x) = operator X i x := by
  rw [apply_of_proj i hx (bound i x), partialSum, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold term
  split
  · have e : reflectedDegree D i a =
        a + displacement D .pos i t + displacement D .neg i (a i+t).toNat := by
      funext j
      simp only [Pi.add_apply, reflectedDegree, displacement, Int.toNat_of_nonneg ‹0 ≤ a i+t›]
      ring
    rw [e, LinearMap.smul_apply, Module.End.mul_apply, map_smul,
      X.proj_dp_of_proj (X.proj_dp_of_proj hx .pos i t)]
  · rw [LinearMap.zero_apply, map_zero]

/-- Intertwining with the weight projections expresses reflection of degrees. -/
theorem proj (a : ι → ℤ) (x : X.obj.V) :
    X.p.proj (reflectedDegree D i a) (operator X i x) = operator X i (X.p.proj a x) := by
  suffices e : X.p.proj (reflectedDegree D i a) * operator X i = operator X i * X.p.proj a from
    LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro j
  have h := reflected i (X := X) (a := X.p.degree j) (x := X.p.basis j) (by simp)
  rw [Module.End.mul_apply, Module.End.mul_apply, WeightBasis.proj_basis]
  have e := X.p.projectors.apply_of_mem
    (b := reflectedDegree D i (X.p.degree j)) (x := operator X i (X.p.basis j))
    ⟨_,h⟩ (reflectedDegree D i a)
  change X.p.proj _ _ = _ at e
  rw [e, (Function.Involutive.injective (reflectedDegree_twice (D := D) i)).eq_iff]
  split <;> simp

theorem natural {Y : WeightModule D} (f : X ⟶ Y) (x : X.obj.V) :
    f.val.hom.hom (operator X i x) = operator Y i (f.val.hom.hom x) := by
  let g := f.val.hom.hom
  suffices e : g.comp (operator X i) = (operator Y i).comp g from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro j
  let y := X.p.basis j
  have hx : X.p.proj (X.p.degree j) y = y := by simp [y]
  have hy : Y.p.proj (X.p.degree j) (g y) = g y :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm f _)) y).trans
      (congrArg g hx)
  have hh (t : ℕ) (ht : (X.p.integrable i).choose < t) :
      Y.obj.ρ (dp D .pos i t) (g y) = 0 := by
    unfold g
    rw [← f.val.comm, bound i y t ht, map_zero]
  change g (operator X i y) = operator Y i (g y)
  rw [apply_of_proj i hx (bound i y), apply_of_proj i hy hh, partialSum, partialSum,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold term g
  split
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
      map_smul, f.val.comm, f.val.comm]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem injective (hX : X.HasIntegralWeights) : Function.Injective (operator X i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply X.p.basis.ext_elem
  intro j
  let a := X.p.degree j
  have h : X.p.proj a x = 0 := by
    by_contra hn
    have hp : X.p.proj a (X.p.proj a x) = X.p.proj a x :=
      (X.p.projectors.apply_of_mem (b := a) (x := X.p.proj a x) ⟨x,rfl⟩ a).trans (ite_eq_left rfl)
    apply partialSum_ne_zero (hX _ _ hp) hn (bound i _)
    rw [← apply_of_proj i hp (bound i _), ← proj, hx, map_zero]
  have e := X.p.proj_repr a x j
  rw [h, ite_eq_left (show X.p.degree j = a from rfl)] at e
  exact e.symm

/-- The finite quantum reflection as a linear equivalence. -/
def equiv (X : WeightModule D) (i : ι) (hX : X.HasIntegralWeights) : X.obj.V ≃ₗ[k] X.obj.V :=
  LinearEquiv.ofBijective (operator X i)
    ⟨injective i hX, LinearMap.injective_iff_surjective.mp (injective i hX)⟩

@[simp] theorem equiv_apply (hX : X.HasIntegralWeights) (x : X.obj.V) :
    equiv X i hX x = operator X i x := rfl

variable {i} (hx : X.HighestAt i a x) {m : ℕ} (hm : a i = m)
include hx hm

theorem highest : operator X i x = X.obj.ρ (dp D .neg i m) x := by
  rw [apply_of_proj i hx.proj hx.killed, partialSum, sum_range_one, term, hm]
  simp

theorem lowest : operator X i (X.obj.ρ (dp D .neg i m) x) = (-weight (D.param i) (-1))^m • x := by
  rw [apply_of_proj i (hx.reflected hm).proj (fun _ h => hx.raise_past h), partialSum,
    LinearMap.sum_apply, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [term, reflectedDegree_self, hm, neg_add_cancel, ite_eq_left le_rfl, Int.toNat_zero, dp_zero,
      map_one, one_mul, LinearMap.smul_apply, hx.recover hm]
  · intro t ht ht'
    rw [mem_range] at ht
    rw [term, reflectedDegree_self, hm, ite_eq_right (by omega), LinearMap.zero_apply]

theorem square : operator X i (operator X i x) = (-weight (D.param i) (-1))^m • x := by
  rw [highest hx hm, lowest hx hm]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
