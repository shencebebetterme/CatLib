/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:18:47 +08:00
-/
module

public import CatLib.Modular.SphericalClassEquation
public import CatLib.FusionRing.Grading.PrimePower

/-! # The prime-power class equation

In the integral case the spherical class equation forces a non-vacuum
central simple with dimension one occurring in the induced unit. The
argument takes place in the ground field and uses only characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Module
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
  (s : PivotalStructure C) (hs : s.IsSpherical)

include hs in
/-- The non-vacuum terms cannot all have dimension divisible by p.
A term of multiplicity zero imposes no integrality assumption. -/
theorem exists_central_dimension_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (global : ∑ i : SimpleClass C, pivotalDimension k s i.rep ^ 2 = ((p^n : ℕ) : k))
    (integral : ∀ b : SimpleClass (Center C), finrank k (𝟙_ C ⟶ b.rep.1) ≠ 0 →
      ∃ d : ℕ, pivotalDimension k s b.rep.1 = (d : k)) :
    letI := fusionCategory_center k C
    ∃ b : SimpleClass (Center C), b ≠ fusionUnitClass k ∧
      finrank k (𝟙_ C ⟶ b.rep.1) ≠ 0 ∧ pivotalDimension k s b.rep.1 = 1 := by
  let := fusionCategory_center k C
  let u := fusionUnitClass (C := Center C) k
  let m (b : SimpleClass (Center C)) := finrank k (𝟙_ C ⟶ b.rep.1)
  choose d hd using fun b : SimpleClass (Center C) => Classical.byCases
    (p := m b = 0) (q := ∃ d : ℕ, m b ≠ 0 → pivotalDimension k s b.rep.1 = (d : k))
    (fun hb => ⟨0,fun nz => (nz hb).elim⟩)
    (fun hb => ⟨(integral b hb).choose,fun _ => (integral b hb).choose_spec⟩)
  let labels := Finset.univ.erase u
  have total : p^n = 1 + ∑ b ∈ labels, m b * d b := by
    have eq := sphericalClassEquation k s hs
    rw [global] at eq
    have eq' : ((p^n : ℕ) : k) = 1 + ∑ b ∈ labels, (m b : k) * (d b : k) := by
      refine eq.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun b _ => ?_))
      by_cases hz : m b = 0
      · change (m b : k) * _ = _
        rw [hz,Nat.cast_zero,zero_mul,zero_mul]
      · rw [hd b hz]
    exact_mod_cast eq'
  by_contra! none
  have each (b) (mem : b ∈ labels) : p ∣ m b * d b := by
    by_cases hm : m b = 0
    · simp [hm]
    by_cases zero : d b = 0
    · simp [zero]
    have alg := sphericalClass_divisibility k s hs b.rep
    rw [global,hd b hm] at alg
    obtain ⟨a,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_integral_natCast_div zero alg)
    cases a with
    | zero =>
      have nd := none b (Finset.mem_erase.mp mem).1 hm
      exact False.elim (nd (by rw [hd b hm,eq,pow_zero,Nat.cast_one]))
    | succ a =>
      exact dvd_mul_of_dvd_right (eq ▸ dvd_pow_self p (Nat.succ_ne_zero a)) _
  have sum := Finset.dvd_sum each
  have powers : p ∣ p^n := dvd_pow_self _ hn
  rw [total] at powers
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left sum).mpr powers)

end CatLib.FusionCenter

