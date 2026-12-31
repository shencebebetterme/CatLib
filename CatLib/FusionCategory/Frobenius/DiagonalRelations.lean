/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:24:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalForms

/-! # Lifting dependencies among differences -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

variable {T : Set (Form n)} {b : Form n}

theorem annihilate (h : form x b ∈ span k (form x '' T)) (l : K →ₗ[k] k)
    (van : ∀ d ∈ T, l (form x d) = 0) : l (form x b) = 0 := by
  have sub : span k (form x '' T) ≤ LinearMap.ker l := by
    apply span_le.mpr
    rintro _ ⟨d,m,rfl⟩
    exact van d m
  exact sub h

theorem contains_one (h : AlgebraicIndependent k x) (m : form x none ∈ span k (form x '' T)) :
    none ∈ T := by
  by_contra no
  obtain ⟨l,one,v⟩ := tests h 1 (fun _ => 0)
  have z := annihilate m l (fun d hd => by
    rcases d with _|(_|e)
    · exact (no hd).elim
    · simp [form,map_sum,v]
    simp [form,v])
  exact one_ne_zero (one.symm.trans z)

theorem contains_sum (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (m : form x (some none) ∈ span k (form x '' T)) : some none ∈ T := by
  by_contra no
  obtain ⟨l,one,v⟩ := tests h 0 (fun _ => 1)
  have z := annihilate m l (fun d hd => by
    rcases d with _|(_|e)
    · exact one
    · exact (no hd).elim
    simp [form,v])
  apply hn
  simpa [form,map_sum,v] using z

/-- A function on the vertices constant on the designated edges is
constant on every difference in their span. Subtracting the average
annihilates the extra translation coordinate. -/
theorem constant_on (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (a : Edge n) (m : form x (some (some a)) ∈ span k (form x '' T)) (v : Fin n → k)
    (eq : ∀ d : Edge n, some (some d) ∈ T → v d.val.1 = v d.val.2) :
    v a.val.1 = v a.val.2 := by
  let u := (∑ i, v i) / n
  obtain ⟨l,one,w⟩ := tests h 0 (fun i => v i - u)
  have z := annihilate m l (fun d hd => by
    rcases d with _|(_|e)
    · exact one
    · simp [form,map_sum,w,Finset.sum_sub_distrib,nsmul_eq_mul,u,mul_div_cancel₀ _ hn]
    simp [form,w,eq e hd])
  simpa [form,w,sub_eq_zero] using z

variable (v : Fin n → R) (D : Subring R) (u : Rˣ)

theorem close_edges (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (a : Edge n) (m : form x (some (some a)) ∈ span k (form x '' T))
    (edge : ∀ d : Edge n, some (some d) ∈ T → (v d.val.1 - v d.val.2) * (u⁻¹).val ∈ D) :
    (v a.val.1 - v a.val.2) * (u⁻¹).val ∈ D := by
  let r (i : Fin n) := (v a.val.1 - v i) * (u⁻¹).val ∈ D
  have eq (d : Edge n) (hd : some (some d) ∈ T) : r d.val.1 ↔ r d.val.2 := by
    have l := edge d hd
    constructor
    · intro z
      have e := D.add_mem z l
      rwa [← add_mul,sub_add_sub_cancel] at e
    intro z
    have e := D.sub_mem z l
    rwa [← sub_mul,sub_sub_sub_cancel_right] at e
  have same := constant_on h hn a m (fun i => if r i then 1 else 0)
    (fun d hd => by rw [eq d hd])
  have refl : r a.val.1 := by simp [r]
  by_contra bad
  simp [refl,show ¬ r a.val.2 from bad] at same

theorem compatible (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (e : S →+* R) (c : Form n → Rˣ) (val : ∀ d, (c d).val = form v d) :
    Compatible k (form x) e c := by
  intro T b m D u _ mem
  rcases b with _|(_|a)
  · exact mem _ (contains_one h m)
  · exact mem _ (contains_sum h hn m)
  rw [div_eq_mul_inv,Units.val_mul,val]
  refine close_edges v D u h hn a m ?_
  intro d hd
  have t := mem _ hd
  rw [div_eq_mul_inv,Units.val_mul,val] at t
  exact t

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
