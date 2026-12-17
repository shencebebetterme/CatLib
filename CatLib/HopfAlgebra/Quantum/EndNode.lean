/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:12:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortWeights
public import CatLib.HopfAlgebra.Quantum.RootFactorLowering
public import CatLib.HopfAlgebra.Quantum.MinusculeWord

/-! # Exterior tensors at an end node

If `x` has highest weight `ωᵢ`, the vector
`Fᵢx ⊗ x - qᵢ x ⊗ Fᵢx` has weight `2ωᵢ - αᵢ`.
For an ambient module of short weight range, we prove every divided-power
highest relation for this vector. At an end node with a single edge
the new highest weight is the neighboring fundamental weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MinusculeOrbit WeightModule TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  (X : WeightModule D) (i : ι)

namespace EndNode

/-- The alternating tensor of the first two positions on a root string. -/
def wedge (x y : X.obj.V) : (tensor X X).obj.V :=
  (y ⊗ₜ[k] x) - (D.param i : k) • (x ⊗ₜ[k] y)

variable {X i} {x y : X.obj.V} {a b : ι → ℤ}

theorem homogeneous (hx : X.p.proj a x = x) (hy : X.p.proj b y = y) (i : ι) :
    (tensor X X).p.proj (a+b) (wedge X i x y) = wedge X i x y := by
  have e := X.proj_tmul X hy hx
  rw [add_comm] at e
  rw [wedge, map_sub, map_smul, e, X.proj_tmul X hx hy]

private theorem kill (s : Half) (j : ι) {m l r : ℕ}
    (hx : ∀ n > l, X.obj.ρ (dp D s j n) x = 0)
    (hy : ∀ n > r, X.obj.ρ (dp D s j n) y = 0) (hm : l+r < m) :
    (tensor X X).obj.ρ (dp D s j m) (wedge X i x y) = 0 := by
  change (FiniteModuleRep.tensor X.obj X.obj).ρ _ ((y ⊗ₜ[k] x) -
    (D.param i : k) • (x ⊗ₜ[k] y)) = 0
  rw [map_sub, map_smul, kills_tensor D s j hy hx (by omega : r+l < m),
    kills_tensor D s j hx hy hm, smul_zero, sub_zero]

private theorem kill_one (hx : HasWeight D X.obj a x) (hy : HasWeight D X.obj b y)
    (ha : a i = 1) (hb : b i = -1) (hx' : X.obj.ρ (dp D .pos i 1) x = 0)
    (hy' : X.obj.ρ (dp D .neg i 1) y = 0)
    (hxy : X.obj.ρ (dp D .neg i 1) x = y) (hyx : X.obj.ρ (dp D .pos i 1) y = x)
    (s : Half) : (tensor X X).obj.ρ (dp D s i 1) (wedge X i x y) = 0 := by
  change (FiniteModuleRep.tensor X.obj X.obj).ρ _ ((y ⊗ₜ[k] x) -
    (D.param i : k) • (x ⊗ₜ[k] y)) = 0
  rw [map_sub, map_smul, step_tensor D s i hy hx, step_tensor D s i hx hy]
  cases s <;> simp [leftExp, rightExp, ha, hb, hx', hy', hxy, hyx, weight_eq]

private theorem nonzero {α : ι → ℕ} (hx : GradedHighest α X x)
    (hyx : X.obj.ρ (dp D .pos i 1) y = x) : wedge X i x y ≠ 0 := by
  intro h
  change (y ⊗ₜ[k] x) - (D.param i : k) • (x ⊗ₜ[k] y) = 0 at h
  have e := congrArg (TensorProduct.map (X.obj.ρ (dp D .pos i 1))
    (LinearMap.id : X.obj.V →ₗ[k] X.obj.V)) h
  rw [map_sub, map_smul, map_tmul, map_tmul, hyx, hx.killed i 1 (by decide), zero_tmul,
    smul_zero, sub_zero, map_zero] at e
  exact (hx.tensor hx).ne_zero e

end EndNode

open EndNode
variable [DecidableEq ι]

/-- Integral degree at node `i` in a fundamental module. -/
def fundamentalDegree (i : ι) : ι → ℤ := fun j => ((Pi.single i 1 : ι → ℕ) j : ℤ)

omit [DecidableEq ι] in
/-- A local highest vector in a bounded weight interval satisfies the
divided-power lowering relations as long as the quantum integers through
half the radius of the interval are nonzero. -/
theorem WeightModule.lower_of_bound {X : WeightModule D} {x : X.obj.V}
    {a : ι → ℤ} {N : ℕ} (i : ι) (hx : X.p.proj a x = x) (ha : 0 ≤ a i)
    (h : ∀ b, -(N : ℤ) ≤ X.p.degree b i)
    (hq : ∀ m : ℕ, 0 < m → m ≤ N / 2 → quantumInteger k (D.param i) m ≠ 0)
    (he : X.obj.ρ (dp D .pos i 1) x = 0)
    (m : ℕ) (hm : a i < m) : X.obj.ρ (dp D .neg i m) x = 0 := by
  have outside (n : ℕ) (hn : a i - 2 * n < -(N : ℤ)) :
      X.obj.ρ (dp D .neg i n) x = 0 := by
    rw [← X.proj_dp_of_proj hx .neg i n]
    apply X.p.basis.ext_elem
    intro b
    have ne : X.p.degree b ≠ a + displacement D .neg i n := by
      intro e
      have hb := h b
      rw [e] at hb
      simp only [Pi.add_apply, displacement, D.diag] at hb
      omega
    rw [WeightBasis.proj_repr, ite_eq_right ne, map_zero, Finsupp.zero_apply]
  suffices aux : ∀ l m : ℕ, N + 1 ≤ m + l → a i < m → X.obj.ρ (dp D .neg i m) x = 0 from
    aux (N+1) m (by omega) hm
  intro l
  induction l with
  | zero =>
    intro n hn hna
    exact outside n (by omega)
  | succ l ih =>
    intro n hn hna
    by_cases hd : a i - 2 * n < -(N : ℤ)
    · exact outside n hd
    have e := congrArg (X.obj.ρ (dp D .pos i 1)) (ih (n+1) (by omega) (by omega))
    rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg D i n, map_add,
      LinearMap.add_apply, map_mul, Module.End.mul_apply, he, map_zero, zero_add, map_mul,
      Module.End.mul_apply, (X.hasWeight_of_proj hx).factor D, map_smul, map_zero] at e
    have hne := hq (n - (a i).toNat) (by omega) (by omega)
    have neg : quantumInteger k (D.param i) (a i + -(n : ℤ)) =
        -quantumInteger k (D.param i) (n - (a i).toNat : ℕ) := by
      rw [show a i + -(n : ℤ) = -((n - (a i).toNat : ℕ) : ℤ) by omega]
      simp only [quantumInteger, neg_neg]
      ring
    rw [neg] at e
    exact (smul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr hne)

/-- The exterior tensor is a highest vector of weight `2ωᵢ - αᵢ`. -/
theorem GradedHighest.endNode_of_bound {X : WeightModule D} {i : ι} {x : X.obj.V}
    (hx : GradedHighest (Pi.single i 1) X x)
    {N : ℕ} (h : ∀ b j, -(N : ℤ) ≤ X.p.degree b j)
    (hq : ∀ j (m : ℕ), 0 < m → m ≤ N / 2 → quantumInteger k (D.param j) m ≠ 0) (μ : ι → ℕ)
    (hμ : fundamentalDegree i + (fundamentalDegree i + displacement D .neg i 1) =
      fun j => (μ j : ℤ)) :
    GradedHighest μ (WeightModule.tensor X X) (wedge X i x (X.obj.ρ (dp D .neg i 1) x)) := by
  let y := X.obj.ρ (dp D .neg i 1) x
  let a := fundamentalDegree i
  let b := a + displacement D .neg i 1
  have ha : a i = 1 := by simp [a, fundamentalDegree]
  have hb : b i = -1 := by simp [b, ha, displacement, D.diag]
  have hb' (j : ι) (hj : j ≠ i) : b j = (μ j : ℤ) := by
    have e : a j + b j = (μ j : ℤ) := congrFun hμ j
    have ha' : a j = 0 := by simp [a, fundamentalDegree, hj]
    rwa [ha', zero_add] at e
  have px : X.p.proj a x = x := hx.proj
  have py : X.p.proj b y = y := X.proj_dp_of_proj px .neg i 1
  have hp : (WeightModule.tensor X X).p.proj (fun j => (μ j : ℤ)) (wedge X i x y) =
      wedge X i x y := by
    rw [← hμ]
    exact homogeneous px py i
  have ex := hx.killed i 1 (by decide)
  have ey : X.obj.ρ (dp D .pos i 1) y = x := X.raise_lower px i ha ex
  have fy (n : ℕ) (hn : n > 0) : X.obj.ρ (dp D .neg i n) y = 0 := by
    rw [show y = X.obj.ρ (dp D .neg i 1) x from rfl, ← Module.End.mul_apply, ← map_mul,
      dp_mul, map_smul, LinearMap.smul_apply, hx.lower i (n+1) (by simp; omega), smul_zero]
  have ez (j : ι) (hj : j ≠ i) (n : ℕ) (hn : n > 0) :
      X.obj.ρ (dp D .pos j n) y = 0 := by
    rw [show y = X.obj.ρ (dp D .neg i 1) x from rfl,
      ← Module.End.mul_apply, ← map_mul, dp_cross D hj, map_mul, Module.End.mul_apply,
      hx.killed j n hn, map_zero]
  have h1 := kill_one (X.hasWeight_of_proj px) (X.hasWeight_of_proj py)
    ha hb ex (fy 1 (by decide)) rfl ey
  refine ⟨⟨⟨(WeightModule.tensor X X).hasWeight_of_proj hp, ?_⟩, ?_⟩, nonzero hx ey, hp⟩
  · intro j n hn
    by_cases hj : j = i
    · subst j
      by_cases e : n = 1
      · subst n; exact h1 .pos
      apply kill .pos i (hx.killed i) (r := 1) _ (by omega)
      intro m hm
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [← Module.End.mul_apply, ← map_mul, RootFactor.dp_pos_mul_neg_one, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply,
        hx.killed i _ (by omega), map_zero, map_mul, Module.End.mul_apply, hx.killed i _ (by omega),
        map_zero, zero_add]
    exact kill .pos j (hx.killed j) (ez j hj) (by omega)
  · intro j n hn
    by_cases hj : j = i
    · subst j
      by_cases e : n = 1
      · subst n; exact h1 .neg
      exact kill .neg i (hx.lower i) fy (by simp; omega)
    apply kill .neg j (hx.lower j) (r := μ j) _ (by simp [hj]; omega)
    intro m hm
    exact WeightModule.lower_of_bound j py (by rw [hb' j hj]; omega) (fun d => h d j)
      (hq j) (ez j hj 1 (by decide)) m (by rw [hb' j hj]; omega)

/-- In radius two the only quantum integer required is one. -/
theorem GradedHighest.endNode {X : WeightModule D} {i : ι} {x : X.obj.V}
    (hx : GradedHighest (Pi.single i 1) X x)
    (h : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2) (μ : ι → ℕ)
    (hμ : fundamentalDegree i + (fundamentalDegree i + displacement D .neg i 1) =
      fun j => (μ j : ℤ)) :
    GradedHighest μ (WeightModule.tensor X X) (wedge X i x (X.obj.ρ (dp D .neg i 1) x)) := by
  apply hx.endNode_of_bound (N := 2) (fun b j => (h b j).1) _ μ hμ
  intro j m hm hle
  rw [show m = 1 by omega, Nat.cast_one, quantumInteger_one]
  exact one_ne_zero

/-- Radius four covers tensor squares of short-root modules. -/
theorem GradedHighest.endNode_four {X : WeightModule D} {i : ι} {x : X.obj.V}
    (hx : GradedHighest (Pi.single i 1) X x)
    (h : ∀ b j, -4 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 4)
    (hq : ∀ j, quantumInteger k (D.param j) 2 ≠ 0) (μ : ι → ℕ)
    (hμ : fundamentalDegree i + (fundamentalDegree i + displacement D .neg i 1) =
      fun j => (μ j : ℤ)) :
    GradedHighest μ (WeightModule.tensor X X) (wedge X i x (X.obj.ρ (dp D .neg i 1) x)) := by
  apply hx.endNode_of_bound (N := 4) (fun b j => (h b j).1) _ μ hμ
  intro j m hm hle
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · rw [Nat.cast_one, quantumInteger_one]
    exact one_ne_zero
  · simpa using hq j

end CatLib.QuantumGroup.Lusztig
