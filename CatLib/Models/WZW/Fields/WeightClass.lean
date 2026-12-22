/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:43:07 +08:00
-/
module

public import CatLib.Modular.WZW.Longest
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Detecting non-self-dual weights by characters of the weight lattice -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) {k : ℕ}

/-- A character trivial on the Cartan rows takes opposite values on dual labels. -/
theorem charge_class (c : Fin t.rank → ℤ) (m : ℤ)
    (hc : ∀ i, m ∣ ∑ j, t.cartan i j * c j) (a : Weight t k) :
    (-(∑ i, (a.val i : ℤ) * c i)) % m =
      (∑ i, ((t.charge k a).val i : ℤ) * c i) % m := by
  let f (v : Fin t.rank → ℤ) := (∑ i, v i * c i) % m
  have inv (v : Fin t.rank → ℤ) (i) : f (v - v i • t.cartan i) = f v := by
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Int.sub_emod, Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (hc i) _), sub_zero,
      Int.emod_emod]
  let b := t.charge k a
  let x : b.Orbit := ⟨b.translate t.longest,t.longest,rfl⟩
  have e : x.val = -a.vector := by
    apply Subtype.ext
    have h := t.charge_shifted k a
    rw [Weight.shifted_eq,Weight.shifted_eq,Submodule.coe_add,Submodule.coe_add,
      map_add,t.longest_weylVector, neg_add] at h
    exact add_right_cancel h
  have h := t.orbit_invariance f inv b x
  have neg : t.dynkinCoordinates (-a.vector) = -t.dynkinCoordinates a.vector := by
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [Pi.neg_apply, Int.cast_neg, dynkinCoordinates_apply, dynkinCoordinates_apply,
      Submodule.coe_neg, LinearMap.map_neg₂]
  rw [e,neg] at h
  have d : t.dynkinCoordinates a.vector = fun i => (a.val i : ℤ) :=
    t.dynkinCoordinates.apply_symm_apply _
  rw [d] at h
  simp only [f, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h
  exact h

theorem nonselfdual_of_class {i : Fin t.rank} (hi : t.comark i ≤ k)
    (c : Fin t.rank → ℤ) (m : ℤ) (hc : ∀ l, m ∣ ∑ j, t.cartan l j * c j)
    (hn : c i % m ≠ (-c i) % m) :
    ∃ a : Weight t k, t.charge k a ≠ a := by
  let a : Weight t k := ⟨Pi.single i 1,by rwa [level_single]⟩
  refine ⟨a,fun e => hn ?_⟩
  have h := t.charge_class c m hc a
  rw [e] at h
  simpa [a,Pi.single_apply] using h.symm

theorem nonselfdual_E₆ (hk : 1 ≤ k) : ∃ a : Weight E₆ k, E₆.charge k a ≠ a :=
  E₆.nonselfdual_of_class (i := 0) hk ![1,0,-1,0,1,-1] 3 (by decide) (by decide)

/-- The two spin nodes have opposite classes of order four for odd n. -/
theorem nonselfdual_D (n : ℕ) (hn : 4 ≤ n) (odd : Odd n) (hk : 1 ≤ k) :
    ∃ a : Weight (D n hn) k, (D n hn).charge k a ≠ a := by
  let u (x : ℕ) : ℤ := if x = n then -1 else if x+1 = n then 1 else 2*x
  let l : Fin n := ⟨n-1, by omega⟩
  have e : l.val+1=n := by simp [l]; omega
  refine (D n hn).nonselfdual_of_class (i := l) ?_ (fun j => u (j.val+1)) 4 ?_ ?_
  · change (if l.val = 0 ∨ n ≤ l.val + 2 then 1 else 2) ≤ k
    split_ifs <;> omega
  · intro i
    change Fin n at i
    have e (j : Fin n) : CartanMatrix.D n i j * u (j.val+1) =
        entry (i.val+1) (2 * u (i.val+1)) j -
        entry (if i.val+1 = n then n-2 else i.val)
          (u (if i.val+1 = n then n-2 else i.val)) j -
        entry (i.val+2) (if i.val+3 ≤ n then u (i.val+2) else 0) j -
        entry (i.val+3) (if i.val+3 = n then u (i.val+3) else 0) j := by
      generalize u = f
      simp only [CartanMatrix.D, Matrix.of_apply, entry]
      grind (splits := 14)
    change (4 : ℤ) ∣ ∑ j : Fin n, CartanMatrix.D n i j * u (j.val+1)
    simp only [e, Finset.sum_sub_distrib, sum_entry]
    have ho := Nat.odd_iff.mp odd
    split_ifs <;> try omega
    all_goals simp only [u]; split_ifs <;> omega
  · rw [e]
    norm_num [u]

end CatLib.WZW.DynkinType
