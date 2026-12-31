/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:51:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalLifting

/-! # Successive approximations of regular functions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S : Subring K} {x y : R} {n : ℕ}

/-- At each precision n the subset of lifts that are regular on a chart.
One digit can be removed by dividing by p or prescribed by reduction. -/
structure Levels (p : ℕ) (r : R →+* K) (S : Subring K) where
  ring : ℕ → Subring R
  start : ring 0 = ⊤
  first : ring 1 = S.comap r
  lower : ∀ n, ring (n+1) ≤ ring n
  image : ∀ n, (ring (n+1)).map r = S
  power : ∀ {n a}, a ∈ ring (n+1) → a^p ∈ ring (n+2)
  mul : ∀ {n a}, a ∈ ring n → (p : R)*a ∈ ring (n+1)
  div : ∀ {n a}, a ∈ ring (n+1) → r a = 0 → ∃ b ∈ ring n, a = (p : R)*b

def levels {J : Type} [Fintype J] {z : J → R} (d : Reduction p r)
    (c : Coordinates p (r ∘ z) S) : Levels p r S where
  ring := layer p r z S
  start := rfl
  first := rfl
  lower := lower c.mem p
  image := image_layer d c
  power := pow_mem_layer
  mul := mul_mem_layer
  div := fun {n _} => divide_layer d c n

namespace Levels

variable (L : Levels p r S)

def regular : Subring R := ⨅ n, L.ring n

omit [CharP K p] [Fact p.Prime] in
theorem all_iff : x ∈ L.regular ↔ ∀ n, x ∈ L.ring n := Subring.mem_iInf

omit [CharP K p] [Fact p.Prime] in
theorem reduce (m : x ∈ L.ring (n+1)) : r x ∈ S := (L.image n).le ⟨_,m,rfl⟩

omit [CharP K p] [Fact p.Prime] in
theorem multiple (x : R) (n : ℕ) : (p : R)^n*x ∈ L.ring n := by
  induction n with
  | zero => rw [L.start]; exact Subring.mem_top _
  | succ n ih => rw [pow_succ',mul_assoc]; exact L.mul ih

omit [CharP K p] [Fact p.Prime] in
theorem adjust (h : r x ∈ S) : (p : R)^n*x ∈ L.ring (n+1) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    rw [L.first]
    exact h
  | succ n ih => rw [pow_succ',mul_assoc]; exact L.mul ih

omit [CharP K p] [Fact p.Prime] in
theorem congr (h : x ∈ L.ring n) (e : (p : R)^n ∣ y-x) : y ∈ L.ring n := by
  obtain ⟨b,hb⟩ := e
  rw [sub_eq_iff_eq_add.mp hb]
  exact (L.ring n).add_mem (L.multiple b n) h

omit [CharP K p] [Fact p.Prime] in
theorem extend (h : x ∈ L.ring n) :
    ∃ b : R, x + (p : R)^n*b ∈ L.ring (n+1) := by
  induction n generalizing x with
  | zero => exact ⟨-x,by simp⟩
  | succ n ih =>
    obtain ⟨a,m,e⟩ := (L.image (n+1)).ge (L.reduce h)
    obtain ⟨c,mc,l⟩ := L.div ((L.ring (n+1)).sub_mem h (L.lower _ m))
      (by rw [map_sub,e,sub_self])
    obtain ⟨b,hb⟩ := ih mc
    refine ⟨b,?_⟩
    have H : x + (p : R)^(n+1)*b = a + (p : R)*(c+(p : R)^n*b) := by
      rw [sub_eq_iff_eq_add.mp l,pow_succ]
      ring
    rw [H]
    exact (L.ring _).add_mem m (L.mul hb)

variable [IsDomain R] [CharZero R]

theorem drop (h : (p : R)*x ∈ L.ring (n+1)) : x ∈ L.ring n := by
  obtain ⟨b,m,e⟩ := L.div h (by rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul])
  have nz : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rwa [mul_left_cancel₀ nz e]

theorem last (h : (p : R)^n*x ∈ L.ring (n+1)) : r x ∈ S := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact L.reduce h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (L.drop h)

theorem cancel (m : x ∈ L.regular) (u : (r x)⁻¹ ∈ S) (nz : r x ≠ 0)
    (h : x*y ∈ L.ring n) : y ∈ L.ring n := by
  induction n with
  | zero => rw [L.start]; exact Subring.mem_top _
  | succ n ih =>
    obtain ⟨a,ha⟩ := L.extend (ih (L.lower _ h))
    have ok := (L.ring (n+1)).sub_mem
      ((L.ring _).mul_mem ((L.all_iff.mp m) (n+1)) ha) h
    rw [mul_add,add_sub_cancel_left,mul_left_comm x] at ok
    have ma := S.mul_mem u (L.last ok)
    rw [map_mul,inv_mul_cancel_left₀ nz] at ma
    have ans := (L.ring (n+1)).sub_mem ha (L.adjust ma)
    rwa [add_sub_cancel_right] at ans

theorem invert {a : Rˣ} (m : a.val ∈ L.regular) (u : (r a.val)⁻¹ ∈ S) :
    (a⁻¹).val ∈ L.regular := by
  apply L.all_iff.mpr
  intro n
  apply L.cancel m u (a.isUnit.map r).ne_zero
  simp

end Levels

omit [Fact p.Prime] [CharP K p] in
theorem layer_le {J : Type} {z : J → R} {T : Subring K} (L : Levels p r T)
    (h : S ≤ T) (m : ∀ j, z j ∈ L.regular) (n : ℕ) :
    layer p r z S n ≤ L.ring n := by
  match n with
  | 0 => rw [L.start]; exact le_top
  | 1 => rw [L.first]; exact fun _ k => h k
  | n+2 =>
    have sub := layer_le L h m (n+1)
    exact step_le (fun j => L.all_iff.mp (m j) _) (fun _ k => L.power (sub k))
      (fun _ k => L.mul (sub k))

end CatLib.Frobenius.External.Companion.Specialization
