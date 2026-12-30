/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:39 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCycle
public import CatLib.GroupTheory.CyclicAssociator

/-! # Fixed associator classes at prime order

The product over the middle degree is multiplicative in each of the
outside degrees. Its diagonal therefore changes by a square when the
generator changes. A non-involutive automorphism of a group of prime
order fixes only the trivial third cohomology class.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsAssociatorCocycle

variable {G A : Type*} [Group G] [Fintype G] [CommGroup A] {ω : G → G → G → A}
  (h : IsAssociatorCocycle ω)
include h

/-- The cyclic obstruction changes quadratically on taking powers.
The ambient group need not be cyclic. -/
theorem cycle_pow (g : G) (m : ℕ) :
    associatorCycle ω (g ^ m) = associatorCycle ω g ^ (m * m) := by
  have left (x y z : G) : ∏ b, ω (x*y) b z = (∏ b, ω x b z) * ∏ b, ω y b z := by
    have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun b _ => h x y b z)
    have s : ∏ b, ω x (y*b) z = ∏ b, ω x b z :=
      Equiv.prod_comp (Equiv.mulLeft y) (fun b => ω x b z)
    have t : ∏ b, ω x y (b*z) = ∏ b, ω x y b :=
      Equiv.prod_comp (Equiv.mulRight z) (ω x y)
    simp only [Finset.prod_mul_distrib,s,t] at e
    exact mul_right_cancel (e.trans (by ac_rfl))
  have right (x y z : G) : ∏ b, ω x b (y*z) = (∏ b, ω x b y) * ∏ b, ω x b z := by
    have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun b _ => h x b y z)
    have s : ∏ b, ω (x*b) y z = ∏ b, ω b y z :=
      Equiv.prod_comp (Equiv.mulLeft x) (fun b => ω b y z)
    have t : ∏ b, ω x (b*y) z = ∏ b, ω x b z :=
      Equiv.prod_comp (Equiv.mulRight y) (fun b => ω x b z)
    simp only [Finset.prod_mul_distrib,s,t] at e
    exact mul_left_cancel (e.trans (by ac_rfl))
  let f (z : G) := MonoidHom.mk' (fun x => ∏ b, ω x b z) (fun x y => left x y z)
  let k := MonoidHom.mk' (fun y => ∏ b, ω g b y) (right g)
  rw [pow_mul]
  exact (map_pow (f (g^m)) g m).trans (congrArg (· ^ m) (map_pow k g m))

end CatLib.IsAssociatorCocycle

namespace CatLib
variable {G A : Type*} [CommGroup G] [Fintype G] [CommGroup A] {ω : G → G → G → A}

/-- The obstruction over the entire group agrees at a generator with the
period around its orbit. -/
theorem associatorCycle_eq_period (ω : G → G → G → A) (g : G)
    (gen : ∀ a, ∃ m : ℕ, g ^ m = a) :
    associatorCycle ω g = ∏ i ∈ Finset.range (orderOf g), ω g (g^i) g := by
  symm
  refine Finset.prod_bij (fun i _ => g ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj e
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using pow_inj_mod.mp e
  · intro a _
    obtain ⟨m,rfl⟩ := gen a
    exact ⟨_,Finset.mem_range.mpr (Nat.mod_lt m (orderOf_pos g)),pow_mod_orderOf g m⟩

/-- A non-involutive change of simple degrees in prime order forces
the invariant normalized associator class to split. -/
theorem IsAssociatorCocycle.trivial_of_moved_square
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (prime : (Nat.card G).Prime) (e : G ≃* G)
    (fixed : AssociatorCohomologous ω (fun a b c => ω (e a) (e b) (e c)))
    (moves : ∃ x : G, e (e x) ≠ x) : AssociatorCohomologous ω 1 := by
  let := Fact.mk prime
  let := isCyclic_of_prime_card (α := G) rfl
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  have gen (a : G) : ∃ m : ℕ, g ^ m = a :=
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hg a))
  have fixed_g : associatorCycle ω g = associatorCycle ω (e g) :=
    (fixed.choose_spec.cycle_eq g).trans (Equiv.prod_comp e.toEquiv (fun b => ω (e g) b (e g)))
  have divides : orderOf (associatorCycle ω g) ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_of_pow_eq_one (h.cycle_pow_card g)
  have trivial : associatorCycle ω g = 1 := by
    rcases prime.eq_one_or_self_of_dvd _ divides with hn | hn
    · exact orderOf_eq_one_iff.mp hn
    obtain ⟨m,hm⟩ := gen (e g)
    rw [← hm, h.cycle_pow] at fixed_g
    have mod := pow_inj_mod.mp ((pow_one _).trans fixed_g)
    rw [hn,← orderOf_eq_card_of_forall_mem_zpowers hg] at mod
    have sq : e (e g) = g := by
      rw [← hm, map_pow, ← hm, ← pow_mul]
      exact (pow_inj_mod.mpr mod.symm).trans (pow_one _)
    obtain ⟨x,hx⟩ := moves
    obtain ⟨t,rfl⟩ := gen x
    exact (hx (by rw [map_pow,map_pow,sq])).elim
  rw [associatorCycle_eq_period ω g gen] at trivial
  obtain ⟨j,hj⟩ := h.exists_cochain_of_period n g gen trivial
  exact ⟨j,fun a b c => by rw [← hj]; exact (one_mul _).symm⟩

end CatLib
