/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:38:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortPath
public import CatLib.HopfAlgebra.Quantum.EndNode

/-! # Following a short string in a larger ambient module

The coordinate bound on the string can be much smaller than the
ambient degree bound. We use rank-one lowering at each nonnegative
coordinate to recover a one-step string in this situation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MinusculeOrbit
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι} {X : WeightModule D}
  {μ ν : ι → ℤ} {x : X.obj.V}

namespace StringPoint

theorem step_of_bound {N : ℕ} (b : ∀ d j, -(N : ℤ) ≤ X.p.degree d j)
    (hq : ∀ j (m : ℕ), 0 < m → m ≤ N / 2 → quantumInteger k (D.param j) m ≠ 0)
    (h : StringPoint X μ x) (i : ι) (hi : μ i = 1)
    (shift : ν = μ + displacement D .neg i 1)
    (bound : ∀ j, -1 ≤ ν j ∧ ν j ≤ 1)
    (neg : ∀ j, ν j = -1 → j = i) :
    StringPoint X ν (X.obj.ρ (dp D .neg i 1) x) := by
  have rev := h.raise_lower i hi
  let y := X.obj.ρ (dp D .neg i 1) x
  have py : X.p.proj ν y = y := by
    rw [shift]
    exact X.proj_dp_of_proj h.proj .neg i 1
  have vi : ν i = -1 := by simp [shift, displacement, D.diag, hi]
  have up (j : ι) (m : ℕ) (hm : (if ν j = source .pos then 1 else 0) < m) :
      X.obj.ρ (dp D .pos j m) y = 0 := by
    unfold y
    rw [← Module.End.mul_apply, ← map_mul]
    by_cases ne : j = i
    · subst j
      rw [source, ite_eq_left vi] at hm
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [RootFactor.dp_pos_mul_neg_one, map_add, LinearMap.add_apply, map_mul,
        Module.End.mul_apply, h.kills .pos i (n+1) (by rw [hi,source]; split_ifs <;> omega),
        map_zero, map_mul, Module.End.mul_apply, h.kills .pos i n
          (by rw [hi,source,ite_eq_right (by decide)]; exact Nat.lt_of_succ_lt_succ hm),
        map_zero, zero_add]
    rw [dp_cross D ne, map_mul, Module.End.mul_apply]
    by_cases hn : μ j = -1 ∧ m = 1
    · rw [hn.2]
      apply (h.back j hn.1).zero
      simp only [Pi.add_apply, displacement, source, Nat.cast_one, one_mul]
      intro e
      have sym := D.symm i j
      have hiz : D.A i j = 0 := by omega
      rw [hiz, mul_zero] at sym
      have hz := (mul_eq_zero.mp sym.symm).resolve_left
        (show (D.d j : ℤ) ≠ 0 by exact_mod_cast (D.pos j).ne')
      exact ne (neg j (by simp [shift, displacement, hz, hn.1]))
    rw [h.kills .pos j m (by simp only [source]; split_ifs <;> omega), map_zero]
  refine ⟨⟨py,X.hasWeight_of_proj py,?_⟩, ?_, ?_⟩
  · intro s j m hm
    cases s with
    | pos => exact up j m hm
    | neg =>
      by_cases ne : ν j = -1
      · rw [neg j ne, ← Module.End.mul_apply, ← map_mul, dp_mul, map_smul,
          LinearMap.smul_apply, h.kills .neg i (m+1) (by split_ifs <;> omega), smul_zero]
      have := bound j
      exact WeightModule.lower_of_bound j py (by omega) (fun d => b d j) (hq j)
        (up j 1 (by simp [source,ne])) m
        (by simp only [source] at hm; split_ifs at hm <;> omega)
  · intro hz
    exact h.ne (rev.symm.trans (by rw [hz, map_zero]))
  · intro j hj
    rw [neg j hj, rev]
    have e : ν + displacement D .pos i 1 = μ := by
      funext l
      simp [shift, displacement]
    rw [e]
    exact h.toShortVector

end StringPoint

namespace ShortPath
variable {m : ℕ} {node : Fin m → ι} {label : Fin (m+1) → ι → ℤ}

/-- A short path in the tensor setting, allowing larger ambient degree bounds. -/
theorem follow_of_bound {N : ℕ} (p : ShortPath D node label) {a : ι → ℕ} (ha : label 0 = fun i => (a i : ℤ))
    {Y : WeightModule D} {y : Y.obj.V} (hy : GradedHighest a Y y)
    (b : ∀ l i, -(N : ℤ) ≤ Y.p.degree l i)
    (hq : ∀ i (m : ℕ), 0 < m → m ≤ N / 2 → quantumInteger k (D.param i) m ≠ 0) :
    ∃ v : Fin (m+1) → Y.obj.V, (∀ j, StringPoint Y (label j) (v j)) ∧
      ∀ j : Fin m, Y.obj.ρ (dp D .neg (node j) 1) (v j.castSucc) = v j.succ ∧
        Y.obj.ρ (dp D .pos (node j) 1) (v j.succ) = v j.castSucc := by
  let v := Fin.induction (motive := fun _ : Fin (m+1) => Y.obj.V) y
    (fun j z => Y.obj.ρ (dp D .neg (node j) 1) z)
  have next (j : Fin m) : v j.succ = Y.obj.ρ (dp D .neg (node j) 1) (v j.castSucc) := by
    simp [v]
  have points (j) : StringPoint Y (label j) (v j) := by
    induction j using Fin.induction with
    | zero =>
      have hp : Y.p.proj (label 0) y = y := ha.symm ▸ hy.proj
      rw [show v 0 = y by simp [v]]
      have hs : ShortVector Y (label 0) y := by
        refine ⟨hp,Y.hasWeight_of_proj hp,?_⟩
        intro s i n hn
        have hu := p.bound 0 i
        simp only [ha] at hn hu
        cases s
        · exact hy.killed i n (by omega)
        · exact hy.lower i n (by simp only [source] at hn; split_ifs at hn <;> omega)
      refine ⟨hs,hy.ne_zero,?_⟩
      intro i hi
      rw [ha] at hi
      change (a i : ℤ) = -1 at hi
      omega
    | succ j ih =>
      rw [next]
      apply StringPoint.step_of_bound b hq ih _ (p.active j) _ (p.bound _) (p.negative j)
      funext i
      simp [p.step, displacement, sub_eq_add_neg]
  exact ⟨v,points,fun j => ⟨(next j).symm,by rw [next, (points j.castSucc).raise_lower _ (p.active j)]⟩⟩

end ShortPath
end CatLib.QuantumGroup.Lusztig
