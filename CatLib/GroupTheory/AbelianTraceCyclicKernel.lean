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
namespace CatLib

variable {G A : Type*} [CommGroup G] [CommGroup A]

private theorem rotate_product_pow (g : G) (f : G → A) {m : ℕ} (hm : g^m = 1) :
    ∏ i ∈ Finset.range m, f (g^i * g) = ∏ i ∈ Finset.range m, f (g^i) := by
  have e := (Finset.prod_range_succ' (fun i => f (g^i)) m).symm.trans
    (Finset.prod_range_succ (fun i => f (g^i)) m)
  simpa only [pow_zero, hm, pow_succ, mul_left_inj] using e

private theorem rotate_product (g : G) (f : G → A) :
    ∏ i ∈ Finset.range (orderOf g), f (g^i * g) = ∏ i ∈ Finset.range (orderOf g), f (g^i) :=
  rotate_product_pow g f (pow_orderOf_eq_one g)

/-- The cyclic period is unchanged by arbitrary changes of tensorator,
including those which change the unit constraints. -/
theorem AssociatorCohomologous.period_eq {ω η : G → G → G → A}
    (h : AssociatorCohomologous ω η) (g : G) {m : ℕ} (hm : g^m = 1) :
    ∏ i ∈ Finset.range m, ω g (g^i) g = ∏ i ∈ Finset.range m, η g (g^i) g := by
  obtain ⟨j,hj⟩ := h
  have e := Finset.prod_congr (s₁ := Finset.range m) rfl
    (fun i _ => hj.coherence g (g^i) g)
  simp only [Finset.prod_mul_distrib, mul_comm g (g^_)] at e
  rw [rotate_product_pow g (fun z => j z g) hm, rotate_product_pow g (j g) hm] at e
  apply mul_left_cancel (a := (∏ i ∈ Finset.range m, j g (g^i)) *
    (∏ i ∈ Finset.range m, j (g^i) g))
  exact e.trans (by ac_rfl)

namespace IsAssociatorCocycle

variable {η : G → G → G → A} (hη : IsAssociatorCocycle η) (nη : IsNormalizedAssociator η)
include hη nη

/-- Multiplying the pentagon over a generator orbit computes the period
with any power of that generator in the first variable. -/
theorem period_pow (g : G) (m : ℕ) :
    ∏ i ∈ Finset.range (orderOf g), η (g^m) (g^i) g =
      (∏ i ∈ Finset.range (orderOf g), η g (g^i) g) ^ m := by
  let N := orderOf g
  let P (a : G) (m : ℕ) := ∏ i ∈ Finset.range m, η a (g^i) g
  have period_succ (a : G) : P (a*g) N = P a N * P g N := by
    have he := Finset.prod_congr (s₁ := Finset.range N) rfl (fun i _ => hη a g (g^i) g)
    simp only [Finset.prod_mul_distrib, mul_comm g (g^_)] at he
    rw [show N = orderOf g from rfl, rotate_product g (η a g), rotate_product g (fun z => η a z g)] at he
    change P (a*g) N * _ = _ * P a N * P g N at he
    apply mul_right_cancel (b := ∏ i ∈ Finset.range N, η a g (g^i))
    exact he.trans (by ac_rfl)
  change P (g^m) N = (P g N) ^ m
  induction m with
  | zero => simp [P, nη.left]
  | succ m ih => rw [pow_succ, period_succ, ih, pow_succ]

/-- A normalized cocycle with trivial period at a generator is a coboundary.
No braiding or choice of roots of scalar values is required. -/
theorem exists_cochain_of_period (g : G) (repr : ∀ a, ∃ m : ℕ, g^m = a)
    (period_g : ∏ i ∈ Finset.range (orderOf g), η g (g^i) g = 1) :
    ∃ j : G → G → A, η = associatorCoboundary j := by
  classical
  let l (a : G) := (repr a).choose
  have hl (a : G) := (repr a).choose_spec
  let N := orderOf g
  let P (a : G) (m : ℕ) := ∏ i ∈ Finset.range m, η a (g^i) g
  have step (a : G) (m : ℕ) : P a (m+1) = P a m * η a (g^m) g := Finset.prod_range_succ _ _
  have period (a : G) : P a N = 1 := by
    obtain ⟨m, rfl⟩ := repr a
    exact (hη.period_pow nη g m).trans (by rw [period_g, one_pow])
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
  exact ⟨j, funext fun a => funext fun b => funext fun z => (all a b z).symm⟩

end IsAssociatorCocycle

namespace AbelianThreeCocycle

/-- Multiplying the hexagon over a cyclic subgroup identifies the
associator period with a power of the self-crossing. -/
theorem Laws.period {ω : G → G → G → A} {c : G → G → A} (h : Laws ω c)
    (g : G) {m : ℕ} (hm : g^m = 1) :
    ∏ i ∈ Finset.range m, ω g (g^i) g = c g g ^ m := by
  have base (y : G) : ω g y g * c g (y*g) = c g g * c g y := by
    apply mul_left_cancel (a := ω y g g)
    exact Eq.trans (by ac_rfl) ((h.hexagon_right g y g).trans (by ac_rfl))
  have e := Finset.prod_congr (s₁ := Finset.range m) rfl (fun i _ => base (g^i))
  rw [Finset.prod_mul_distrib, rotate_product_pow g (c g) hm,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_left_inj] at e
  exact e

/-- For any finite cyclic group, the underlying ordinary associator class
vanishes when the diagonal trace is trivial. -/
theorem exists_cyclic_associator_cochain [Finite G] [IsCyclic G] (v : cocycles G A)
    (diag : ∀ x, v.val.2 x x = 1) :
    ∃ j : G → G → A, v.val.1 = associatorCoboundary j := by
  classical
  obtain ⟨η, hη, nη, gauge⟩ := v.property.pentagon.exists_normalized
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have repr (a : G) : ∃ n : ℕ, g^n = a := mem_powers_iff_mem_zpowers.mpr (hg a)
  have period_g : ∏ i ∈ Finset.range (orderOf g), η g (g^i) g = 1 := by
    rw [← gauge.period_eq g (pow_orderOf_eq_one g), v.property.period g (pow_orderOf_eq_one g),
      diag,one_pow]
  obtain ⟨j₀,hj₀⟩ := gauge
  obtain ⟨j,hj⟩ := hη.exists_cochain_of_period nη g repr period_g
  refine ⟨j*j₀, ?_⟩
  funext x y z
  calc
    _ = η x y z * associatorCoboundary j₀ x y z := hj₀ x y z
    _ = _ := by rw [hj]; simp [associatorCoboundary, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end AbelianThreeCocycle
end CatLib
