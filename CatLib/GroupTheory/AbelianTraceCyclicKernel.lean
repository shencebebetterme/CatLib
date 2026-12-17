/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:53:20 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import CatLib.GroupTheory.AssociatorNormalization

/-! # Integrating a cyclic associator with trivial self-crossing

For a generator g put J(x,gⁿ) = ∏_{i<n} ω(x,gⁱ,g). The full period is
one: it is multiplicative in x by the pentagon, and at x=g it telescopes
by the hexagon and c(g,g)=1. This makes J well defined on the group.
The pentagon then propagates δJ=ω from the third entry g to every power.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

private theorem rotate_product (g : G) (f : G → A) :
    ∏ i ∈ Finset.range (orderOf g), f (g^i * g) = ∏ i ∈ Finset.range (orderOf g), f (g^i) := by
  let N := orderOf g
  have e := (Finset.prod_range_succ' (fun i => f (g^i)) N).symm.trans
    (Finset.prod_range_succ (fun i => f (g^i)) N)
  simpa only [N, pow_zero, pow_orderOf_eq_one, pow_succ, mul_left_inj] using e

/-- For any finite cyclic group, the underlying ordinary associator class
vanishes when the diagonal trace is trivial. -/
theorem exists_cyclic_associator_cochain [Finite G] [IsCyclic G] (v : cocycles G A)
    (diag : ∀ x, v.val.2 x x = 1) :
    ∃ j : G → G → A, v.val.1 = associatorCoboundary j := by
  classical
  let ω := v.val.1
  let c := v.val.2
  have h : Laws ω c := v.property
  obtain ⟨η, hη, nη, j₀, hj₀⟩ := h.pentagon.exists_normalized
  let w := v / boundary G A j₀
  have hw : Laws w.val.1 w.val.2 := w.property
  have wη (x y z) : w.val.1 x y z = η x y z :=
    (div_eq_iff_eq_mul).mpr (hj₀ x y z)
  have wd (x : G) : w.val.2 x x = 1 := by
    change v.val.2 x x / (j₀ x x / j₀ x x) = 1
    simp [diag]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have repr (a : G) : ∃ n : ℕ, g^n = a := mem_powers_iff_mem_zpowers.mpr (hg a)
  let l (a : G) := (repr a).choose
  have hl (a : G) := (repr a).choose_spec
  let N := orderOf g
  let P (a : G) (m : ℕ) := ∏ i ∈ Finset.range m, η a (g^i) g
  have step (a : G) (m : ℕ) : P a (m+1) = P a m * η a (g^m) g := Finset.prod_range_succ _ _
  have period_g : P g N = 1 := by
    have base (y : G) : η g y g * w.val.2 g (y*g) = w.val.2 g y := by
      have e := hw.hexagon_right g y g
      rw [wd, one_mul, wη, wη] at e
      exact mul_left_cancel (a := η y g g) (by simpa only [mul_assoc, mul_left_comm, mul_comm] using e)
    have he := Finset.prod_congr (s₁ := Finset.range N) rfl (fun i _ => base (g^i))
    rw [Finset.prod_mul_distrib, rotate_product g] at he
    simpa only [P, N, mul_eq_right] using he
  have period_succ (a : G) : P (a*g) N = P a N * P g N := by
    have he := Finset.prod_congr (s₁ := Finset.range N) rfl (fun i _ => hη a g (g^i) g)
    simp only [Finset.prod_mul_distrib, mul_comm g (g^_)] at he
    rw [show N = orderOf g from rfl, rotate_product g (η a g), rotate_product g (fun z => η a z g)] at he
    change P (a*g) N * _ = _ * P a N * P g N at he
    apply mul_right_cancel (b := ∏ i ∈ Finset.range N, η a g (g^i))
    exact he.trans (by ac_rfl)
  have period (a : G) : P a N = 1 := by
    obtain ⟨m, rfl⟩ := repr a
    induction m with
    | zero => simp [P, nη.left]
    | succ m ih => rw [pow_succ, period_succ, ih, period_g, mul_one]
  have shift (a : G) (m : ℕ) : P a (m+N) = P a m := by
    rw [Nat.add_comm, show P a (N+m) = P a N *
      ∏ i ∈ Finset.range m, η a (g^(N+i)) g from Finset.prod_range_add _ _ _]
    simp only [period, pow_add, N, pow_orderOf_eq_one, one_mul, P]
  have reduce (a : G) (m : ℕ) : P a (m%N) = P a m := by
    have e (q : ℕ) : P a (m%N + N*q) = P a (m%N) := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, shift, ih]
    rw [← e (m/N), Nat.mod_add_div]
  let j a b := P a (l b)
  have jp (a : G) (m : ℕ) : j a (g^m) = P a m := by
    change P a (l (g^m)) = P a m
    rw [← reduce a (l _), ← reduce a m, pow_inj_mod.mp (hl (g^m))]
  have jg (a : G) : j a g = 1 := by simpa [P, nη.middle] using jp a 1
  have stepj (a b : G) : j a (b*g) = j a b * η a b g := by
    obtain ⟨m,rfl⟩ := repr b
    rw [← pow_succ, jp, jp, step]
  have onej (a : G) : j a 1 = 1 := by simpa [P] using jp a 0
  have base (a b : G) : associatorCoboundary j a b g = η a b g := by
    rw [associatorCoboundary, jg, jg, stepj, one_mul, one_mul, mul_div_cancel_left]
  have all (a b z : G) : associatorCoboundary j a b z = η a b z := by
    obtain ⟨m,rfl⟩ := repr z
    induction m with
    | zero => simp [associatorCoboundary, nη.right, onej]
    | succ m ih =>
      have e := associatorCoboundary_isCocycle j a b (g^m) g
      rw [base, ih, base, base, ← hη a b (g^m) g] at e
      exact mul_left_cancel (a := η (a*b) (g^m) g) (by simpa only [pow_succ] using e)
  refine ⟨j*j₀, ?_⟩
  funext x y z
  calc
    _ = η x y z * associatorCoboundary j₀ x y z := hj₀ x y z
    _ = _ := by rw [← all]; simp [associatorCoboundary, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end CatLib.AbelianThreeCocycle
