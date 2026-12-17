/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:29:48 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricFermion

/-! # The metric complement of a transparent odd line

If the radical of a finite pre-metric group consists of the identity and an
element of order two with nontrivial quadratic value, that element splits off
orthogonally. The remaining pre-metric group is metric (EGNO 9.15.4(ii)).
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open Multiplicative

variable {k G : Type*} [Field k] [CommGroup G] [Finite G] (Q : PreMetricForm k G)

/-- The quadratic form inherited by a subgroup. -/
def restrict (H : Subgroup G) : PreMetricForm k H where
  q x := Q.q x.val
  inv x := Q.inv x.val
  polar_mul x y z := Q.polar_mul x.val y.val z.val

private theorem polar_comm (g h : G) :
    polarization Q.q g h = polarization Q.q h g := by
  simp only [polarization, mul_comm g h, mul_comm (Q.q g) (Q.q h)]

/-- A transparent odd element can be detected by a sign character. -/
theorem exists_sign_character (u : G) (odd : Q.q u ≠ 1)
    (rad : ∀ x, polarization Q.q u x = 1) :
    ∃ d : G →* Multiplicative (ZMod 2), d u = ofAdd 1 := by
  have nonsquare := Q.not_square_of_radical odd rad
  obtain ⟨d,h⟩ := exists_parity_character (v := Additive.ofMul u) (by
    rintro ⟨a,ha⟩
    exact nonsquare ⟨a.toMul, congrArg Additive.toMul ha⟩)
  exact ⟨{ toFun := fun g => ofAdd (d (Additive.ofMul g))
           map_one' := d.map_zero
           map_mul' := fun g h => d.map_add (Additive.ofMul g) (Additive.ofMul h) }, h⟩

/-- Orthogonal decomposition, with the specified element as generator of the
first factor and the restricted form on a genuinely nondegenerate complement. -/
theorem exists_metric_complement (u : G) (ord : u * u = 1) (odd : Q.q u ≠ 1)
    (rad : ∀ x, polarization Q.q u x = 1)
    (only : ∀ g, (∀ x, polarization Q.q g x = 1) → g = 1 ∨ g = u) :
    ∃ (H : Subgroup G) (e : Multiplicative (ZMod 2) × H ≃* G),
      e (ofAdd 1,1) = u ∧ (∀ h : H, e (1,h) = h.val) ∧
      (∀ h : H, Q.q (u * h.val) = Q.q u * Q.q h.val) ∧ (Q.restrict H).IsMetric := by
  obtain ⟨d,dr⟩ := Q.exists_sign_character u odd rad
  let T := Multiplicative (ZMod 2)
  have cases : ∀ n : T, n = 1 ∨ n = ofAdd (1 : ZMod 2) := by decide
  have non : ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have two : ofAdd (1 : ZMod 2) * ofAdd 1 = 1 := by decide
  let s : T →* G := {
    toFun := fun n => if n = 1 then 1 else u
    map_one' := by simp
    map_mul' := fun a b => by
      rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;> simp [ord,two,non] }
  have sect (n : T) : d (s n) = n := by rcases cases n with rfl | rfl <;> simp [s,dr,non]
  let e : T × d.ker ≃* G := {
    toFun := fun p => s p.1 * p.2.val
    invFun := fun a => (d a, ⟨a / s (d a), by simp [MonoidHom.mem_ker, sect]⟩)
    left_inv := by
      rintro ⟨n,h⟩
      have one : d h.val = 1 := h.property
      apply Prod.ext
      · simp [sect, one]
      · apply Subtype.ext
        change s n * h.val / s (d (s n * h.val)) = h.val
        rw [map_mul, sect, one, mul_one]
        exact mul_div_cancel_left _ _
    right_inv := fun a => mul_div_cancel (s (d a)) a
    map_mul' := by rintro ⟨a,x⟩ ⟨b,y⟩; change s (a*b) * (x.val*y.val) = _; rw [map_mul]; ac_rfl }
  refine ⟨d.ker, e, by change s (ofAdd 1) * 1 = u; simp [s,non],
    fun h => by change s 1 * h.val = _; rw [map_one,one_mul],
    fun h => div_eq_one.mp (rad h.val), ?_⟩
  intro g hg
  have all (a : G) : polarization Q.q g.val a = 1 := by
    obtain ⟨⟨n,h⟩,rfl⟩ := e.surjective a
    change polarization Q.q g.val (s n * h.val) = 1
    rw [Q.polar_comm, Q.polar_mul, Q.polar_comm h.val, show polarization Q.q g.val h.val = 1 from hg h,
      mul_one]
    rcases cases n with rfl | rfl
    · rw [map_one]
      have h1 := Q.polar_mul 1 1 g.val
      rw [one_mul] at h1
      exact (mul_eq_left.mp h1.symm)
    · simpa only [s, MonoidHom.coe_mk, OneHom.coe_mk, if_neg non] using rad g.val
  rcases only g.val all with h | h
  · exact Subtype.ext h
  · exact False.elim (non (dr.symm.trans (h ▸ g.property)))

end CatLib.PreMetricForm
