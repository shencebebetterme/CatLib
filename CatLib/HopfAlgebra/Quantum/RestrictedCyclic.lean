/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:00:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallAugmentation
public import CatLib.HopfAlgebra.Quantum.IntegralSimple
public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType

/-! # Cyclic vectors for the small quantum group

On a restricted highest line all period generators vanish. Moving the
periods through small elements gives cyclicity for the small algebra.
The same argument on the other side detects vectors by their top
coefficient. Neither argument needs a dimension formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.GradedHighest
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
    {a : ι → ℕ} {X : WeightModule D} [Simple X] {x : X.obj.V} (hx : GradedHighest a X x)
    (ha : ∀ i, a i < l)
local notation "P" => X.p.proj (fun i => (a i : ℤ))
local notation "R" => X.obj.ρ

include odd hl hp hedge hx ha

/-- The restricted highest vector generates under the ordinary generators alone. -/
theorem small_cyclic (v : X.obj.V) : ∃ r ∈ small D, R r x = v := by
  obtain ⟨r,rfl⟩ := X.cyclic hx.proj hx.ne_zero v
  suffices H : ∀ t ∈ small D, ∃ z ∈ small D, R z x = R r (R t x) by
    simpa using H 1 (one_mem _)
  induction r using period_induction D odd hl hp with
  | base r hr =>
    exact fun t ht => ⟨r*t, mul_mem hr ht, by rw [map_mul]; rfl⟩
  | period s i =>
    intro t ht
    have e : R (dp D s i l) x = 0 := by
      cases s
      · exact hx.killed i l (by omega)
      · exact hx.lower i l (ha i)
    exact ⟨_, period_commutator_small D odd hl hp hedge s i ht, by
      rw [map_sub, LinearMap.sub_apply, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, e, map_zero, sub_zero]⟩
  | smul c r ih =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := ih t ht
    exact ⟨_, (small D).smul_mem hz c, by simp only [map_smul, LinearMap.smul_apply, ez]⟩
  | add r u hr hu =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := hr t ht
    obtain ⟨w,hw,ew⟩ := hu t ht
    exact ⟨_, add_mem hz hw, by simp only [map_add, LinearMap.add_apply, ez, ew]⟩
  | mul r u hr hu =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := hu t ht
    rw [map_mul, Module.End.mul_apply, ← ez]
    exact hr z hz

/-- A nonzero vector has a small translate with prescribed highest coefficient. -/
theorem small_top_of_gap (gap : ∀ s i v, (P) (R (dp D s i l) v) = 0)
    {v : X.obj.V} (hv : v ≠ 0) : ∃ r ∈ small D, (P) (R r v) = x := by
  have hf := fun i => quantumFactorial_ne_zero_of_lt_order (hp i) odd hl (ha i)
  obtain ⟨r,hr⟩ := (hx.hasIntegralWeights hf).cyclic v hv x
  suffices H : ∀ t ∈ small D, ∃ z ∈ small D, ∀ w, (P) (R z w) = (P) (R t (R r w)) by
    obtain ⟨z,hz,ez⟩ := H 1 (one_mem _)
    exact ⟨z,hz, by simpa only [hr, map_one, Module.End.one_apply, hx.proj] using ez v⟩
  clear hr
  induction r using period_induction D odd hl hp with
  | base r hr =>
    exact fun t ht => ⟨t*r, mul_mem ht hr, by intro w; rw [map_mul]; rfl⟩
  | period s i =>
    intro t ht
    refine ⟨_, neg_mem (period_commutator_small D odd hl hp hedge s i ht), fun w => ?_⟩
    rw [neg_sub, map_sub, LinearMap.sub_apply, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, map_sub, gap, sub_zero]
  | smul c r ih =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := ih t ht
    exact ⟨_, (small D).smul_mem hz c, by intro y; simp only [map_smul, LinearMap.smul_apply, ez]⟩
  | add r u hr hu =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := hr t ht
    obtain ⟨w,hw,ew⟩ := hu t ht
    exact ⟨_, add_mem hz hw, by intro y; simp only [map_add, LinearMap.add_apply, ez, ew]⟩
  | mul r u hr hu =>
    intro t ht
    obtain ⟨z,hz,ez⟩ := hr t ht
    obtain ⟨w,hw,ew⟩ := hu z hz
    exact ⟨w, hw, by intro y; rw [ew, ez, map_mul, Module.End.mul_apply]⟩

end CatLib.QuantumGroup.Lusztig.GradedHighest
