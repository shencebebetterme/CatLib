/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:55:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestString
public import CatLib.HopfAlgebra.Quantum.IntegralTensor
public import CatLib.HopfAlgebra.Quantum.WeightWord

/-! # The lower highest vector in a rank-one tensor product

In the tensor product of highest strings of lengths one and `n+1`,
the first lowering steps give a second highest vector of degree `n`.
The integral toral character supplies the lowering bound even when
quantum factorials at higher orders vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MinusculeOrbit WeightModule TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {D : Datum k (Fin 1)}
  {X Y : WeightModule D} {x : X.obj.V} {y : Y.obj.V}

/-- The Clebsch–Gordan vector `x ⊗ Fy - [n+1] q^(-n-1) Fx ⊗ y`
is nonzero and satisfies every divided-power highest relation at degree `n`. -/
theorem GradedHighest.rankOne_pair {n : ℕ} (hx : GradedHighest (fun _ => 1) X x)
    (hy : GradedHighest (fun _ => n+1) Y y)
    (hn : quantumFactorial (D.param 0) (n+1) ≠ 0) :
    ∃ z, GradedHighest (fun _ => n) (X.tensor Y) z := by
  let c := quantumInteger k (D.param 0) (n+1 : ℕ)
  let d := c * weight (D.param 0) (-((n+1 : ℕ) : ℤ))
  let u := X.obj.ρ (dp D .neg 0 1) x
  let v := Y.obj.ρ (dp D .neg 0 1) y
  let z : (X.tensor Y).obj.V := (x ⊗ₜ[k] v) - d • (u ⊗ₜ[k] y)
  have hc : c ≠ 0 := right_ne_zero_of_mul ((quantumFactorial_succ _ _).trans_ne hn)
  have ax : X.HighestAt 0 (fun _ => ((1 : ℕ) : ℤ)) x :=
    ⟨hx.integralWeight (by intro i; simp [quantumFactorial_succ, quantumInteger_one]), hx.killed 0⟩
  have ay : Y.HighestAt 0 (fun _ => ((n+1 : ℕ) : ℤ)) y :=
    ⟨hy.integralWeight (fun i => by rw [Subsingleton.elim i 0]; exact hn), hy.killed 0⟩
  have au := ax.shift .neg 0 1
  have av := ay.shift .neg 0 1
  have az : (X.tensor Y).IntegralWeight (fun _ => (n : ℤ)) z := by
    have h₁ := ax.tensor av
    have h₂ := au.tensor ay.toIntegralWeight
    have e₁ : (fun _ : Fin 1 => ((1 : ℕ) : ℤ)) +
        ((fun _ => ((n+1 : ℕ) : ℤ)) + displacement D .neg 0 1) = fun _ => (n : ℤ) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp only [Pi.add_apply, displacement, D.diag, Nat.cast_succ, Nat.cast_zero]
      omega
    rw [e₁] at h₁
    rw [add_right_comm, add_assoc, e₁] at h₂
    dsimp only [z]
    rw [sub_eq_add_neg, ← neg_smul]
    exact h₁.add (h₂.smul (-d))
  have eu : X.obj.ρ (dp D .pos 0 1) u = x :=
    X.raise_lower hx.proj 0 rfl (hx.killed 0 1 (by decide))
  have ev : Y.obj.ρ (dp D .pos 0 1) v = c • y := by
    dsimp only [v]
    rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg D 0 0, map_add,
      LinearMap.add_apply, map_mul, Module.End.mul_apply, hy.killed 0 1 (by decide),
      map_zero, zero_add, dp_zero, one_mul, hy.weight.factor D, Nat.cast_zero, neg_zero, add_zero]
  have hz : z ≠ 0 := by
    intro e
    change (x ⊗ₜ[k] v) - d • (u ⊗ₜ[k] y) = 0 at e
    have h := congrArg (TensorProduct.map (LinearMap.id : X.obj.V →ₗ[k] X.obj.V)
      (Y.obj.ρ (dp D .pos 0 1))) e
    rw [map_sub, map_smul, map_tmul, map_tmul, ev, hy.killed 0 1 (by decide), tmul_zero,
      smul_zero, sub_zero, LinearMap.id_apply, tmul_smul, map_zero] at h
    exact smul_ne_zero hc (hx.tensor hy).ne_zero h
  have top : (X.tensor Y).HighestAt 0 (fun _ => (n : ℤ)) z := by
    refine ⟨az, ?_⟩
    intro r hr
    change (FiniteModuleRep.tensor X.obj Y.obj).ρ _ ((x ⊗ₜ[k] v) - d • (u ⊗ₜ[k] y)) = 0
    rw [map_sub, map_smul]
    by_cases h : r = 1
    · subst r
      rw [step_tensor D .pos 0 hx.weight (Y.hasWeight_of_proj av.proj),
        step_tensor D .pos 0 (X.hasWeight_of_proj au.proj) hy.weight,
        hx.killed 0 1 (by decide), hy.killed 0 1 (by decide), eu, ev, zero_tmul, tmul_zero,
        smul_zero, smul_zero, zero_add, add_zero, leftExp, rightExp, weight_zero, one_smul,
        tmul_smul, smul_smul, show d * weight (D.param 0) (↑(n+1 : ℕ)) = c by
          dsimp only [d]
          rw [mul_assoc, ← weight_add, neg_add_cancel, weight_zero, mul_one],
        sub_self]
    rw [kills_tensor D .pos 0 (hx.killed 0) (r := 1) (fun _ h => ay.raise_past h) (by omega),
      kills_tensor D .pos 0 (l := 1) (fun _ h => ax.raise_past h) (hy.killed 0) (by omega),
      smul_zero, sub_zero]
  refine ⟨z, ⟨⟨(X.tensor Y).hasWeight_of_proj az.proj, ?_⟩, ?_⟩, hz, az.proj⟩
  · intro i
    rw [Subsingleton.elim i 0]
    exact top.killed
  · intro i
    rw [Subsingleton.elim i 0]
    exact top.lower_zero (m := n) rfl

end CatLib.QuantumGroup.Lusztig
