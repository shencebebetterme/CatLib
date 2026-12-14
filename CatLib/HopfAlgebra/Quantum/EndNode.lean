module

public import CatLib.HopfAlgebra.Quantum.ShortWeights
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

/-- The exterior tensor is a highest vector of weight `2ωᵢ - αᵢ`.
It is enough to know the ambient degree bound, even at a root of unity. -/
theorem GradedHighest.endNode {X : WeightModule D} {i : ι} {x : X.obj.V}
    (hx : GradedHighest (Pi.single i 1) X x)
    (h : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2) (μ : ι → ℕ)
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
    apply X.dp_vanish_of_degree h py
    simp only [Pi.add_apply, displacement, D.diag, hb]
    omega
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
      apply X.dp_vanish_of_degree h py
      simp only [Pi.add_apply, displacement, D.diag, hb]
      omega
    exact kill .pos j (hx.killed j) (ez j hj) (by omega)
  · intro j n hn
    by_cases hj : j = i
    · subst j
      by_cases e : n = 1
      · subst n; exact h1 .neg
      exact kill .neg i (hx.lower i) fy (by simp; omega)
    apply kill .neg j (hx.lower j) (r := μ j) _ (by simp [hj]; omega)
    intro m hm
    by_cases e : m = 1
    · subst m
      exact X.lower_zero_of_raise_zero h py j (by rw [hb' j hj]; omega) (ez j hj _ (by decide))
    apply X.dp_vanish_of_degree h py
    simp only [Pi.add_apply, displacement, D.diag, hb' j hj]
    omega

end CatLib.QuantumGroup.Lusztig
