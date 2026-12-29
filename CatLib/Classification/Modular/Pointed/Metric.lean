/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:22:17 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricGroup
public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Finite coordinates for a metric group with a ribbon sign

The quadratic function records self-braidings. A character of order dividing two
records the choice of spherical dimensions. We keep the coordinates separate
so that forgetting the choice of ribbon structure amounts to dropping the sign.
-/

@[expose] public section
noncomputable section

namespace CatLib.LowRankPointed

open AbelianThreeCocycle

variable {n : ℕ} [NeZero n]

/-- Decode exponents as complex units, using the standard character. -/
def root (a : ZMod n) : ℂˣ :=
  (rootsOfUnityCircleEquiv n (ZMod.rootsOfUnityAddChar n a)).val

theorem root_injective : Function.Injective (@root n _) :=
  fun _ _ h => (bijective_rootsOfUnityAddChar n).injective
    ((rootsOfUnityCircleEquiv n).injective (Subtype.ext h))

theorem exists_root (z : ℂˣ) (h : z ^ n = 1) : ∃ a : ZMod n, root a = z := by
  obtain ⟨j, hj⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar n
    ⟨z, (mem_rootsOfUnity _ _).mpr h⟩
  exact ⟨j, congrArg Subtype.val hj⟩

@[simp] theorem root_zero : root (0 : ZMod n) = 1 := by
  simp [root]

theorem root_add (a b : ZMod n) : root (a+b) = root a * root b := by
  rw [root, AddChar.map_add_eq_mul, map_mul]
  rfl

theorem root_sub (a b : ZMod n) : root (a-b) = root a / root b := by
  rw [eq_div_iff_mul_eq', ← root_add, sub_add_cancel]

theorem root_nsmul (a : ZMod n) (d : ℕ) : root (d • a) = root a ^ d := by
  induction d with
  | zero => simp
  | succ d h => rw [succ_nsmul, root_add, h, pow_succ]

variable {G : Type*} [CommGroup G] [Finite G]

/-- Twice the period of a cyclic subgroup kills the value of every quadratic
form at its generator, including in even order. -/
theorem q_pow_period (Q : PreMetricForm ℂ G) (x : G) (m : ℕ) (h : x ^ m = 1) :
    Q.q x ^ (2*m) = 1 := by
  change Q.toQuadraticForm.val x ^ (2*m) = 1
  rw [pow_mul, pow_two, ← bilinear_self, ← map_pow, h, map_one]

/-- Exponents of the self-braiding and of the ribbon sign. -/
structure Table (G : Type*) (n : ℕ) where
  q : G → ZMod n
  sign : G → ZMod 2

namespace Table

variable (t : Table G n)

/-- Exponents of double braidings. -/
def polar (x y : G) : ZMod n := t.q (x*y) - (t.q x + t.q y)

/-- The requirements on a premetric form and a sign, in residue rings. -/
def Coherent : Prop :=
  (∀ x, t.q x⁻¹ = t.q x) ∧
  (∀ x y z, t.polar (x*y) z = t.polar x z + t.polar y z) ∧
  (∀ x y, t.sign (x*y) = t.sign x + t.sign y)

instance [Fintype G] : Decidable t.Coherent := by unfold Coherent; infer_instance

/-- The additional condition for the polar form to have trivial radical. -/
def Nondegenerate : Prop := ∀ x, (∀ y, t.polar x y = 0) → x = 1

instance [Fintype G] [DecidableEq G] : Decidable t.Nondegenerate := by
  unfold Nondegenerate
  infer_instance

/-- A metric table also has trivial radical. -/
def Valid : Prop := t.Coherent ∧ t.Nondegenerate

instance [Fintype G] [DecidableEq G] : Decidable t.Valid := by unfold Valid; infer_instance

omit [Finite G] in
theorem polarization_root (x y : G) :
    polarization (fun g => root (t.q g)) x y = root (t.polar x y) := by
  rw [polarization, polar, root_sub, root_add]

variable {t}

/-- Decode the quadratic function before testing nondegeneracy. -/
def Coherent.form (h : t.Coherent) : PreMetricForm ℂ G where
  q x := root (t.q x)
  inv x := congrArg root (h.1 x)
  polar_mul x y z := by simp only [polarization_root, h.2.1, root_add]

theorem Coherent.metric_iff (h : t.Coherent) : h.form.IsMetric ↔ t.Nondegenerate := by
  have eq (x y : G) : polarization h.form.q x y = 1 ↔ t.polar x y = 0 := by
    change polarization (fun g => root (t.q g)) x y = 1 ↔ _
    rw [polarization_root, ← root_zero (n := n), root_injective.eq_iff]
  unfold PreMetricForm.IsMetric Nondegenerate
  simp only [eq]

/-- Decode the sign character. -/
def Coherent.character (h : t.Coherent) : G →* ℂˣ :=
  MonoidHom.mk' (fun x => root (t.sign x)) (fun x y => by rw [h.2.2, root_add])

omit [NeZero n] [Finite G] in
theorem Coherent.character_sq (h : t.Coherent) (x : G) : h.character x ^ 2 = 1 := by
  change root (t.sign x) ^ 2 = 1
  rw [← root_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, root_zero]

abbrev Valid.form (h : t.Valid) : PreMetricForm ℂ G := h.1.form

theorem Valid.metric (h : t.Valid) : h.form.IsMetric := h.1.metric_iff.mpr h.2

abbrev Valid.character (h : t.Valid) : G →* ℂˣ := h.1.character

omit [NeZero n] [Finite G] in
theorem Valid.character_sq (h : t.Valid) (x : G) : h.character x ^ 2 = 1 :=
  h.1.character_sq x

variable {H : Type*} [CommGroup H] [Finite H]

/-- Reading off a table after choosing generators of the group of simple classes. -/
def Describes (t : Table G n) (Q : PreMetricForm ℂ H) (χ : H →* ℂˣ) (e : G ≃* H) : Prop :=
  (∀ x, Q.q (e x) = root (t.q x)) ∧ (∀ x, χ (e x) = root (t.sign x))

variable {Q : PreMetricForm ℂ H} {χ : H →* ℂˣ} {e : G ≃* H}

omit [Finite G] in
theorem Describes.polarization (d : t.Describes Q χ e) (x y : G) :
    CatLib.polarization Q.q (e x) (e y) = root (t.polar x y) := by
  rw [← polarization_root, CatLib.polarization, CatLib.polarization, ← map_mul, d.1, d.1, d.1]

omit [Finite G] in
theorem Describes.coherent (d : t.Describes Q χ e) : t.Coherent := by
  refine ⟨fun x => root_injective ?_, fun x y z => root_injective ?_,
    fun x y => root_injective ?_⟩
  · rw [← d.1, ← d.1, map_inv, Q.inv]
  · rw [root_add, ← d.polarization, ← d.polarization, ← d.polarization, map_mul, Q.polar_mul]
  · rw [root_add, ← d.2, ← d.2, ← d.2, map_mul, map_mul]

omit [Finite G] in
theorem Describes.valid (d : t.Describes Q χ e) (hm : Q.IsMetric) : t.Valid := by
  refine ⟨d.coherent,fun x hx => e.injective ?_⟩
  rw [map_one]
  refine hm _ fun y => ?_
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [d.polarization, hx, root_zero]

/-- Two simultaneous equalities test whether a relabeling identifies two tables. -/
def Agrees (t u : Table G n) (f : G → G) : Prop :=
  (∀ x, t.q x = u.q (f x)) ∧ (∀ x, t.sign x = u.sign (f x))

instance [Fintype G] (t u : Table G n) (f : G → G) : Decidable (t.Agrees u f) := by
  unfold Agrees
  infer_instance

omit [Finite G] in
theorem Describes.change {u : Table G n} (d : t.Describes Q χ e) (f : G ≃* G)
    (a : u.Agrees t f) : u.Describes Q χ (f.trans e) :=
  ⟨fun x => (d.1 (f x)).trans (congrArg root (a.1 x).symm),
    fun x => (d.2 (f x)).trans (congrArg root (a.2 x).symm)⟩

omit [Finite G] in
theorem Describes.agrees {u : Table G n} {f : G ≃* H} (d : t.Describes Q χ e)
    (d' : u.Describes Q χ f) : t.Agrees u (e.trans f.symm) := by
  refine ⟨fun x => root_injective ?_, fun x => root_injective ?_⟩
  · rw [← d.1, ← d'.1, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  · rw [← d.2, ← d'.2, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

end Table
end CatLib.LowRankPointed
