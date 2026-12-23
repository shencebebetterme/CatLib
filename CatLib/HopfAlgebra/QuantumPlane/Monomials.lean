/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:57:11 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Presentation

/-! # Left and right multiplication in normal order -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]
variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase
local notation "A" => Plane d
local notation "x" => gen d Letter.X
local notation "y" => gen d Letter.Y
local notation "g" => gen d Letter.G

section Commute
variable {B : Type*} [Ring B] [Algebra k B]
omit [NeZero n] in
theorem mul_pow {a b : B} {w : k} (e : a * b = w • (b * a)) (i : ℕ) :
    a * b^i = w^i • (b^i * a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,mul_assoc,e,mul_smul_comm,
      smul_smul,← mul_assoc,pow_succ]

omit [NeZero n] in
theorem pow_mul {a b : B} {w : k} (e : a * b = w • (b * a)) (i : ℕ) :
    a^i * b = w^i • (b * a^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,e,mul_smul_comm,← mul_assoc,ih,smul_mul_assoc,
      smul_smul,pow_succ',mul_assoc]

variable (k) in
def up (i : ZMod n) : k := if i + 1 = 0 then 0 else 1

theorem nil_step {a : B} (e : a^n = 0) (i : ZMod n) :
    a^(i.val+1) = up (k := k) i • a^(i+1).val := by
  have h : ((i.val+1 : ℕ) : ZMod n) = i+1 := by simp
  by_cases t : i.val+1 = n
  · have w : i+1 = 0 := by rw [← h,t,ZMod.natCast_self]
    simp [up,t,e,w]
  · have hlt : i.val+1 < n := by have := i.val_lt; omega
    have w : (i+1).val = i.val+1 := by rw [← h,ZMod.val_natCast_of_lt hlt]
    have u : i+1 ≠ 0 := by intro he; simp [he] at w
    simp [up,u,w]

theorem cycle_step {a : B} (e : a^n = 1) (i : ZMod n) :
    a^(i.val+1) = a^(i+1).val := by
  rw [pow_eq_pow_mod _ e,← ZMod.val_natCast (n := n)]
  simp

end Commute

def mon (i j r : ZMod n) : A := x ^ i.val * y ^ j.val * g ^ r.val

omit [NeZero n] in
@[simp] theorem mon_zero : mon d 0 0 0 = 1 := by simp [mon]

theorem x_left (i j r : ZMod n) :
    x * mon d i j r = up (k := k) i • mon d (i+1) j r := by
  rw [mon,← mul_assoc,← mul_assoc,← pow_succ',nil_step (k := k) (laws d).xn,
    smul_mul_assoc,smul_mul_assoc,mon]

theorem y_left (i j r : ZMod n) :
    y * mon d i j r = χ (M*i) • up (k := k) j • mon d i (j+1) r := by
  rw [mon,← mul_assoc,← mul_assoc,mul_pow (laws d).yx,phase_pow,ZMod.natCast_zmod_val,
    smul_mul_assoc,smul_mul_assoc,mul_assoc _ y,← pow_succ',nil_step (k := k) (laws d).yn,
    mul_smul_comm,smul_mul_assoc,mon]

theorem g_left (i j r : ZMod n) :
    g * mon d i j r = χ (i-M*j) • mon d i j (r+1) := by
  rw [mon,← mul_assoc,← mul_assoc,mul_pow (laws d).gx,phase_pow,ZMod.natCast_zmod_val,one_mul,
    smul_mul_assoc,smul_mul_assoc,mul_assoc _ g,mul_pow (laws d).gy,phase_pow,
    ZMod.natCast_zmod_val,mul_smul_comm,smul_mul_assoc,smul_smul,← phase_add,neg_mul,
    ← sub_eq_add_neg,mul_assoc,mul_assoc,← pow_succ',cycle_step (laws d).gn,mon,mul_assoc]

theorem x_right (i j r : ZMod n) :
    mon d i j r * x = χ (r+M*j) • up (k := k) i • mon d (i+1) j r := by
  rw [mon,mul_assoc,pow_mul (laws d).gx,phase_pow,ZMod.natCast_zmod_val,one_mul,
    mul_smul_comm,← mul_assoc,mul_assoc _ _ x,pow_mul (laws d).yx,phase_pow,
    ZMod.natCast_zmod_val,mul_smul_comm,smul_mul_assoc,smul_smul,← phase_add,← mul_assoc,
    ← pow_succ,nil_step (k := k) (laws d).xn,smul_mul_assoc,smul_mul_assoc,mon]

theorem y_right (i j r : ZMod n) :
    mon d i j r * y = χ (-(M*r)) • up (k := k) j • mon d i (j+1) r := by
  rw [mon,mul_assoc,pow_mul (laws d).gy,phase_pow,ZMod.natCast_zmod_val,neg_mul,
    mul_smul_comm,← mul_assoc,mul_assoc _ _ y,← pow_succ,nil_step (k := k) (laws d).yn,
    mul_smul_comm,smul_mul_assoc,mon]

theorem g_right (i j r : ZMod n) :
    mon d i j r * g = mon d i j (r+1) := by
  rw [mon,mul_assoc,← pow_succ,cycle_step (laws d).gn,mon]

omit [NeZero n] in
/-- Induction by left multiplication, with no assumption on the normal forms. -/
theorem generator_induction (P : Plane d → Prop) (one : P 1)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : k) a, P a → P (r • a))
    (step : ∀ l a, P a → P (gen d l * a)) (a : Plane d) : P a := by
  let f := RingQuot.mkAlgHom k (Relation d)
  obtain ⟨u,rfl⟩ := RingQuot.mkAlgHom_surjective k (Relation d) a
  suffices ∀ b, P b → P (f u * b) by simpa [f] using this 1 one
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro b hb
    rw [f.commutes,← Algebra.smul_def]
    exact smul _ _ hb
  | grade1 i => exact step i
  | mul u v hu hv =>
    intro b hb
    rw [map_mul,mul_assoc]
    exact hu _ (hv _ hb)
  | add u v hu hv =>
    intro b hb
    rw [map_add,add_mul]
    exact add _ _ (hu _ hb) (hv _ hb)

abbrev Index (n : ℕ) := ZMod n × ZMod n × ZMod n
def normal (p : Index n) : A := mon d p.1 p.2.1 p.2.2

theorem span_normal : Submodule.span k (Set.range (normal d)) = ⊤ := by
  let U := Submodule.span k (Set.range (normal d))
  have mem (i j r : ZMod n) : mon d i j r ∈ U := Submodule.subset_span ⟨(i,j,r),rfl⟩
  apply top_unique
  intro a _
  apply generator_induction d (fun b => b ∈ U) (by simpa using mem 0 0 0)
    (fun _ _ => U.add_mem) (fun t _ => U.smul_mem t) _ a
  intro l b hb
  induction hb using Submodule.span_induction with
  | mem b h =>
    obtain ⟨⟨i,j,r⟩,rfl⟩ := h
    change gen d l * mon d i j r ∈ U
    cases l with
    | X => rw [x_left]; exact U.smul_mem _ (mem _ _ _)
    | Y => rw [y_left]; exact U.smul_mem _ (U.smul_mem _ (mem _ _ _))
    | G => rw [g_left]; exact U.smul_mem _ (mem _ _ _)
  | zero => simp
  | add b e _ _ hb he => rw [mul_add]; exact U.add_mem hb he
  | smul t b _ hb => rw [mul_smul_comm]; exact U.smul_mem _ hb

end CatLib.QuantumPlane
