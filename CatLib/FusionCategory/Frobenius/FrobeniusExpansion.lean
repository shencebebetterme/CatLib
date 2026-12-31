/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:48:41 +08:00
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-! # Frobenius expansions modulo a nilpotent ideal -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {J R S : Type} [Fintype J] [CommRing R] [CommRing S]
    {p : ℕ} [Fact p.Prime] [CharP R p] {z : J → R}

def mon (z : J → R) (e : J → ℕ) : R := ∏ j, z j ^ e j

def digit (z : J → R) (e : J → Fin p) : R := mon z (fun j => (e j).val)

def Expanded (p : ℕ) (z : J → R) (x : R) : Prop :=
  ∃ a : (J → Fin p) → R, x = ∑ i, digit z i * (a i)^p

theorem Expanded.add {x y : R} (h : Expanded p z x) (k : Expanded p z y) :
    Expanded p z (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  refine ⟨fun i => a i + b i,?_⟩
  simp only [add_pow_char,mul_add,Finset.sum_add_distrib]

theorem Expanded.neg {x : R} (h : Expanded p z x) : Expanded p z (-x) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨fun i => -(a i),?_⟩
  have eq (x : R) : (-x)^p = -(x^p) := map_neg (frobenius R p) x
  simp only [eq,mul_neg,Finset.sum_neg_distrib]

omit [CharP R p] in
theorem Expanded.term (e : J → ℕ) (u : R) : Expanded p z (mon z e * u^p) := by
  have pos := (Fact.out : p.Prime).pos
  let i : J → Fin p := fun j => ⟨e j % p,Nat.mod_lt _ pos⟩
  let v := mon z (fun j => e j / p)
  have eq : mon z e = digit z i * v^p := by
    unfold digit v mon
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul,← pow_add]
    exact congrArg (z j ^ ·) (by change _ = e j % p + e j / p * p; rw [mul_comm _ p,Nat.mod_add_div])
  refine ⟨Pi.single i (v*u),?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,eq,mul_assoc,mul_pow]
  intro j _ ne
  rw [Pi.single_eq_of_ne ne,zero_pow pos.ne',mul_zero]

omit [CharP R p] in
theorem Expanded.pow (x : R) : Expanded p z (x^p) := by
  simpa [mon] using (Expanded.term (p := p) (z := z) (fun _ => 0) x)

omit [CharP R p] in
theorem Expanded.coord (j : J) : Expanded p z (z j) := by
  have h : mon z (Pi.single j 1) = z j := by
    unfold mon
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _),Pi.single_eq_same,pow_one]
    intro i _ e
    rw [Pi.single_eq_of_ne e,pow_zero]
  simpa only [h,one_pow,mul_one] using (Expanded.term (p := p) (z := z) (Pi.single j 1) 1)

theorem Expanded.sum {I : Type} [Fintype I] (f : I → R)
    (h : ∀ i, Expanded p z (f i)) : Expanded p z (∑ i, f i) := by
  choose a e using h
  refine ⟨fun j => ∑ i, a i j,?_⟩
  simp_rw [e, sum_pow_char,Finset.mul_sum]
  exact Finset.sum_comm

theorem Expanded.mul {x y : R} (h : Expanded p z x) (k : Expanded p z y) :
    Expanded p z (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  rw [Finset.sum_mul]
  apply Expanded.sum
  intro i
  rw [Finset.mul_sum]
  apply Expanded.sum
  intro j
  have e : digit z i * digit z j = mon z (fun l => (i l).val + (j l).val) := by
    simp only [digit,mon,pow_add,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm,e,← mul_pow]
  exact Expanded.term _ _

def pieces (p : ℕ) [Fact p.Prime] [CharP R p] (z : J → R) : Subring R where
  carrier := {x | Expanded p z x}
  zero_mem' := by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using
    (Expanded.pow (z := z) (p := p) (0 : R))
  one_mem' := by simpa using (Expanded.pow (z := z) (p := p) (1 : R))
  add_mem' := Expanded.add
  neg_mem' := Expanded.neg
  mul_mem' := Expanded.mul

def Independent (p : ℕ) (z : J → R) (U : Subring R) : Prop :=
  ∀ a : (J → Fin p) → R, (∀ i, a i ∈ U) →
    ∑ i, digit z i * (a i)^p = 0 → ∀ i, a i = 0

omit [Fact p.Prime] [CharP R p] in
theorem digit_map (f : R →+* S) (i : J → Fin p) : f (digit z i) = digit (f ∘ z) i := by
  simp [mon,digit,map_prod]

omit [Fact p.Prime] [CharP R p] in
theorem Independent.kill {x : R} (r : R →+* S)
    (ind : Independent p (r ∘ z) r.range) (nil : ∀ a : R, r a = 0 → a^p = 0)
    (h : Expanded p z x) (e : r x = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := h
  simp only [map_sum,map_mul,digit_map,map_pow] at e
  have u := ind (r ∘ a) (fun i => ⟨a i,rfl⟩) e
  exact Finset.sum_eq_zero fun i _ => by rw [nil _ (u i),mul_zero]

end CatLib.Frobenius.External.Companion.Specialization
