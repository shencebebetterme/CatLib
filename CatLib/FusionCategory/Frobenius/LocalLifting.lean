/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:51:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusStage

/-! # Lifting an affine ring with a p-basis -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {J R K : Type} [CommRing R] [CommRing K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {r : R →+* K} {S : Subring K} {z : J → R} {a : R}
    {n : ℕ}

structure Reduction (p : ℕ) (r : R →+* K) : Prop where
  onto : Function.Surjective r
  ker : ∀ x, r x = 0 ↔ (p : R) ∣ x

/-- At precision n the ring includes all multiples of p^n. -/
def layer (p : ℕ) (r : R →+* K) (z : J → R) (S : Subring K) : ℕ → Subring R
  | 0 => ⊤
  | 1 => S.comap r
  | n+2 => step p z (layer p r z S (n+1))

variable (m : ∀ j, r (z j) ∈ S)
local notation "L₀" => layer p r z S

include m in
omit [CharP K p] [Fact p.Prime] in
theorem coord (p n : ℕ) (j) : z j ∈ layer p r z S n := by
  match n with
  | 0 => exact Subring.mem_top _
  | 1 => exact m j
  | _+2 => exact step_coord _ _ _ _

include m in
omit [CharP K p] [Fact p.Prime] in
theorem lower (p n : ℕ) : layer p r z S (n+1) ≤ layer p r z S n := by
  cases n with
  | zero => exact le_top
  | succ n => exact step_sub p (coord m _ _)

omit [Fact p.Prime] in
theorem mul_mem_layer (h : a ∈ L₀ n) : (p : R)*a ∈ L₀ (n+1) := by
  cases n with
  | zero =>
    change r ((p : R)*a) ∈ S
    rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
    exact S.zero_mem
  | succ n => exact step_mul p z h

omit [Fact p.Prime] in
theorem multiple (x : R) (n : ℕ) : (p : R)^n*x ∈ L₀ n := by
  induction n with
  | zero => exact Subring.mem_top _
  | succ n ih => rw [pow_succ',mul_assoc]; exact mul_mem_layer ih

omit [CharP K p] [Fact p.Prime] in
theorem pow_mem_layer (h : a ∈ L₀ (n+1)) : a^p ∈ L₀ (n+2) :=
  step_pow p z h

/-- The two properties of the coordinate p-basis needed for lifting. -/
structure Coordinates (p : ℕ) (x : J → K) (S : Subring K) [Fintype J] : Prop where
  mem : ∀ j, x j ∈ S
  ind : Independent p x S
  generate : S ≤ Subring.closure (range x ∪ {y | ∃ a ∈ S, a^p = y})

variable [Fintype J] (d : Reduction p r) (c : Coordinates p (r ∘ z) S)
include d c

omit [Fact p.Prime] in
theorem image_layer (n : ℕ) : (L₀ (n+1)).map r = S := by
  induction n with
  | zero =>
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    obtain ⟨a,rfl⟩ := d.onto x
    exact fun m => ⟨a,m,rfl⟩
  | succ n ih =>
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact ih.le ⟨a,lower (r := r) (z := z) (S := S) c.mem p _ ha,rfl⟩
    rw [layer,step_image r (CharP.cast_eq_zero K p),ih]
    exact c.generate

theorem divide_layer (n : ℕ) (h : a ∈ L₀ (n+1)) (e : r a = 0) :
    ∃ b ∈ L₀ n, a = (p : R)*b := by
  induction n generalizing a with
  | zero =>
    obtain ⟨b,t⟩ := (d.ker a).mp e
    exact ⟨b,Subring.mem_top _,t⟩
  | succ n ih =>
    have m : ∀ j, r (z j) ∈ S := c.mem
    apply divide_step (z := z) r (coord m p (n+1)) _ _ h e
    · rw [image_layer d c]
      exact c.ind
    intro b hb zero
    obtain ⟨x,hx,rfl⟩ := ih hb zero
    have pos := (Fact.out : p.Prime).pos
    have mul : (p : R)*x^p ∈ L₀ (n+1) := by
      cases n with
      | zero => exact mul_mem_layer (n := 0) (Subring.mem_top _)
      | succ n => exact (L₀ (n+2)).mul_mem (natCast_mem _ _) (pow_mem_layer hx)
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    refine ⟨(p : R)^i * ((p : R)*x^p),(L₀ (n+1)).mul_mem
      ((L₀ (n+1)).pow_mem (natCast_mem _ _) _) mul,?_⟩
    rw [mul_pow,show (p : R)^p = (p : R)^(2+i) from congrArg _ e,pow_add,pow_two]
    ring

end CatLib.Frobenius.External.Companion.Specialization
