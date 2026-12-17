/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:20 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ChainContraction

/-! # Following a chain of simple roots in a module of small weight range

A string of integral weights determines an actual string of vectors
by successive lowering steps. We retain the reverse raising equation
at each step. The degree bound on the ambient module and the rank-one
relations control all other divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MinusculeOrbit
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D}
  (hX : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2)
  {μ ν : ι → ℤ} {x : X.obj.V}

include hX in
theorem ShortVector.of_raising (hp : X.p.proj μ x = x)
    (hμ : ∀ j, -1 ≤ μ j ∧ μ j ≤ 1)
    (he : ∀ j, μ j ≠ -1 → X.obj.ρ (dp D .pos j 1) x = 0) :
    ShortVector X μ x := by
  refine ⟨hp, X.hasWeight_of_proj hp, ?_⟩
  intro s j n hn
  have := hμ j
  cases s with
  | pos =>
    simp only [source] at hn
    by_cases h : n = 1
    · subst n; exact he j (by split_ifs at hn <;> omega)
    apply X.dp_vanish_of_degree hX hp
    simp only [Pi.add_apply, displacement, D.diag]
    split_ifs at hn <;> omega
  | neg =>
    simp only [source] at hn
    by_cases h : n = 1 ∧ μ j = 0
    · rw [h.1]
      exact X.lower_zero_of_raise_zero hX hp j h.2 (he j (by omega))
    apply X.dp_vanish_of_degree hX hp
    simp only [Pi.add_apply, displacement, D.diag]
    split_ifs at hn <;> omega

/-- A nonzero point on a simple-root string, with the incoming arrow
recorded at any negative coordinate. -/
structure StringPoint (X : WeightModule D) (μ : ι → ℤ) (x : X.obj.V) : Prop
    extends ShortVector X μ x where
  ne : x ≠ 0
  back : ∀ i, μ i = -1 →
    ShortVector X (μ + displacement D .pos i 1) (X.obj.ρ (dp D .pos i 1) x)

namespace StringPoint

theorem raise_lower (h : StringPoint X μ x) (i : ι) (hi : μ i = 1) :
    X.obj.ρ (dp D .pos i 1) (X.obj.ρ (dp D .neg i 1) x) = x :=
  X.raise_lower h.proj i hi (h.zero .pos i (by rw [hi, source]; decide))

include hX in
theorem step (h : StringPoint X μ x) (i : ι) (hi : μ i = 1)
    (shift : ν = μ + displacement D .neg i 1)
    (bound : ∀ j, -1 ≤ ν j ∧ ν j ≤ 1)
    (neg : ∀ j, ν j = -1 → j = i) :
    StringPoint X ν (X.obj.ρ (dp D .neg i 1) x) := by
  have rev := h.raise_lower i hi
  refine ⟨ShortVector.of_raising hX ?_ bound ?_, ?_, ?_⟩
  · rw [shift]
    exact X.proj_dp_of_proj h.proj .neg i 1
  · intro j hj
    have ne : j ≠ i := by
      rintro rfl
      apply hj
      simp [shift, displacement, D.diag, hi]
    rw [← Module.End.mul_apply, ← map_mul, dp_cross D ne, map_mul, Module.End.mul_apply]
    by_cases hn : μ j = -1
    · apply (h.back j hn).zero
      simp only [Pi.add_apply, displacement, source, Nat.cast_one, one_mul]
      intro e
      have sym := D.symm i j
      have hiz : D.A i j = 0 := by omega
      rw [hiz, mul_zero] at sym
      have hz := (mul_eq_zero.mp sym.symm).resolve_left
        (show (D.d j : ℤ) ≠ 0 by exact_mod_cast (D.pos j).ne')
      exact hj (by simp [shift, displacement, hz, hn])
    rw [h.zero .pos j hn, map_zero]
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

variable {m : ℕ} (D : Datum k ι) (node : Fin m → ι) (label : Fin (m+1) → ι → ℤ)

/-- A sequence of legal lowering steps, tested purely on integral coordinates. -/
structure ShortPath : Prop where
  bound : ∀ j i, -1 ≤ label j i ∧ label j i ≤ 1
  active : ∀ j, label j.castSucc (node j) = 1
  step : ∀ j i, label j.succ i = label j.castSucc i - D.A i (node j)
  negative : ∀ j i, label j.succ i = -1 → i = node j

namespace ShortPath
variable {D node label}

/-- A path beginning at a highest vector gives an honest two-way string. -/
theorem follow (p : ShortPath D node label) {a : ι → ℕ} (ha : label 0 = fun i => (a i : ℤ))
    {Y : WeightModule D} {y : Y.obj.V} (hy : GradedHighest a Y y)
    (b : ∀ l i, -2 ≤ Y.p.degree l i ∧ Y.p.degree l i ≤ 2) :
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
      refine ⟨ShortVector.of_raising b hp (p.bound 0) (fun i _ => hy.killed i 1 one_pos),
        hy.ne_zero,?_⟩
      intro i hi
      rw [ha] at hi
      change (a i : ℤ) = -1 at hi
      omega
    | succ j ih =>
      rw [next]
      apply StringPoint.step b ih _ (p.active j) _ (p.bound _) (p.negative j)
      funext i
      simp [p.step, displacement, sub_eq_add_neg]
  exact ⟨v,points,fun j => ⟨(next j).symm,by rw [next, (points j.castSucc).raise_lower _ (p.active j)]⟩⟩

end ShortPath
end CatLib.QuantumGroup.Lusztig
