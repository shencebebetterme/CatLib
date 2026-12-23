/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:56:11 +08:00
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic

/-! # The algebra H(ω,m) in §7.3 of Shimizu's pivotal cover paper -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]

/-- The coprime residue m and a primitive n-th root. -/
structure Data (k : Type*) [Field k] (n : ℕ) where
  ω : k
  root : IsPrimitiveRoot ω n
  m : (ZMod n)ˣ

variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase

def Data.phase (d : Data k n) (a : ZMod n) : k := d.ω ^ a.val

omit [NeZero n] in
@[simp] theorem phase_zero : χ 0 = 1 := by simp [Data.phase]

theorem phase_add (i j : ZMod n) : χ (i+j) = χ i * χ j := by
  rw [Data.phase,Data.phase,Data.phase,ZMod.val_add,← pow_add]
  exact (pow_eq_pow_mod _ d.root.pow_eq_one).symm

omit [NeZero n] in
@[simp] theorem phase_nat (i : ℕ) : χ (i : ZMod n) = d.ω ^ i := by
  rw [Data.phase,ZMod.val_natCast]
  exact (pow_eq_pow_mod _ d.root.pow_eq_one).symm

omit [NeZero n] in
@[simp] theorem phase_one : χ 1 = d.ω := by simpa using phase_nat d 1

theorem phase_pow (a : ZMod n) (i : ℕ) : (χ a)^i = χ (a * i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,phase_add]

@[simp] theorem phase_eq {a b : ZMod n} : χ a = χ b ↔ a = b :=
  ⟨fun h => ZMod.val_injective n (d.root.pow_inj a.val_lt b.val_lt h),congrArg (χ)⟩

@[simp] theorem phase_eq_one {a : ZMod n} : χ a = 1 ↔ a = 0 := by
  rw [← phase_zero d,phase_eq]

theorem phase_ne (a : ZMod n) : χ a ≠ 0 := pow_ne_zero _ (d.root.ne_zero (NeZero.pos n).ne')

inductive Letter | X | Y | G
open Letter
local notation "ι" => FreeAlgebra.ι k

inductive Relation (d : Data k n) : FreeAlgebra k Letter → FreeAlgebra k Letter → Prop
  | xn : Relation d (ι X ^ n) 0
  | yn : Relation d (ι Y ^ n) 0
  | gn : Relation d (ι G ^ n) 1
  | gx : Relation d (ι G * ι X) (d.phase 1 • (ι X * ι G))
  | gy : Relation d (ι G * ι Y) (d.phase (-d.m.val) • (ι Y * ι G))
  | yx : Relation d (ι Y * ι X) (d.phase d.m.val • (ι X * ι Y))

abbrev Plane (d : Data k n) := RingQuot (Relation d)

def gen (i : Letter) : Plane d := RingQuot.mkAlgHom k (Relation d) (ι i)

local notation "A" => Plane d

structure Laws {B : Type*} [Ring B] [Algebra k B] (f : Letter → B) : Prop where
  xn : f X ^ n = 0
  yn : f Y ^ n = 0
  gn : f G ^ n = 1
  gx : f G * f X = χ 1 • (f X * f G)
  gy : f G * f Y = χ (-M) • (f Y * f G)
  yx : f Y * f X = χ M • (f X * f Y)

omit [NeZero n] in
theorem laws : Laws d (gen d) where
  xn := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.xn (d := d))
  yn := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.yn (d := d))
  gn := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.gn (d := d))
  gx := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.gx (d := d))
  gy := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.gy (d := d))
  yx := by simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.yx (d := d))

variable {B : Type*} [Ring B] [Algebra k B]

def lift (f : Letter → B) (h : Laws d f) : A →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    intro a b e
    cases e <;> simp only [map_mul,map_pow,map_zero,map_one,map_smul,FreeAlgebra.lift_ι_apply]
    · exact h.xn
    · exact h.yn
    · exact h.gn
    · exact h.gx
    · exact h.gy
    · exact h.yx⟩

omit [NeZero n] in
@[simp] theorem lift_gen (f : Letter → B) (h : Laws d f) (i : Letter) :
    lift d f h (gen d i) = f i := by
  rw [gen,lift,RingQuot.liftAlgHom_mkAlgHom_apply,FreeAlgebra.lift_ι_apply]

omit [NeZero n] in
theorem hom_ext {a b : Plane d →ₐ[k] B} (h : ∀ i, a (gen d i) = b (gen d i)) : a = b :=
  RingQuot.ringQuot_ext' k a b (FreeAlgebra.hom_ext (funext h))

end CatLib.QuantumPlane
