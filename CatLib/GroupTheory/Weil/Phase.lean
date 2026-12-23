/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:38:27 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Schrodinger

/-! # The pseudosymplectic extension attached to the Schrödinger cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.BinarySymplectic.Weil
open Multiplicative Module Isocategorical SemidirectProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]
local notation "V" => Space Y
local notation "H" => Y → ℂ
local notation "E" => Module.End ℂ (H)

variable [FiniteDimensional (ZMod 2) Y]
local notation "p" => hyperbolic Y
local notation "Sp" => BinarySymplectic.symplectic (hyperbolic Y)
local notation "D" => BinarySymplectic.datum (hyperbolic Y)
local notation "X" => BinarySymplectic.character (hyperbolic Y)
local notation "Q" => BinarySymplectic.linearPart (hyperbolic Y)


local notation "W" => BinarySymplectic.translations (hyperbolic Y) →* ℂˣ

def bicharacter : (W) →* (W) →* ℂˣ :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => J Y ((X).symm a) ((X).symm b))
    (by intros; rw [map_mul, mul_J])) (by
      intro a b
      apply MonoidHom.ext
      intro c
      change J Y ((X).symm (a*b)) ((X).symm c) = _ * _
      rw [map_mul,J_mul]
      rfl)

theorem skew (a b : W) : b ((D).R a) = bicharacter Y b a / bicharacter Y a b := by
  obtain ⟨x,rfl⟩ := (X).surjective a
  obtain ⟨y,rfl⟩ := (X).surjective b
  change X y ((p).line ((X).symm (X x))) =
    J Y ((X).symm (X y)) ((X).symm (X x)) / J Y ((X).symm (X x)) ((X).symm (X y))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, BinarySymplectic.eval, commutator]

def system : (D).System := ((D).exists_system_with _ (skew Y)).choose

local notation "S" => system Y
abbrev APs := Datum.System.Twist (system Y)
local notation "T" => APs Y
local notation "L" => BinarySymplectic.projection (hyperbolic Y) (system Y)

theorem system_j (x y : V) : (S).j (X x) (X y) = J Y x y := by
  rw [system, ((D).exists_system_with _ (skew Y)).choose_spec]
  change J Y ((X).symm (X x)) ((X).symm (X y)) = _
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

def vector (g : T) : V := ((S).label g).left

theorem vector_mul (g h : T) :
    vector Y (g*h) = ((p).factor (S) (L g) (L h)).val.left *
      (vector Y g * (L g).val (vector Y h)) := by
  unfold vector
  rw [Datum.System.label_mul, BinarySymplectic.q_projection, BinarySymplectic.q_projection,
    mul_left, mul_left]
  change _ * (((p).factor (S) (L g) (L h)).val.right.val _) = _
  rw [show ((p).factor (S) (L g) (L h)).val.right = 1 from
    ((p).factor (S) (L g) (L h)).property]
  rfl

def phase (g : T) (v : V) : ℂˣ :=
  (S).u (Q (L g)) (X v) * (p).form ((L g).val v) (vector Y g)

theorem phase_product (g : T) (x y : V) :
    phase Y g (x*y) * J Y x y =
      phase Y g x * phase Y g y * J Y ((L g).val x) ((L g).val y) := by
  simp only [phase, map_mul, MonoidHom.mul_apply]
  rw [(S).u_mul (Q (L g)) (X x) (X y), (p).linear_char, (p).linear_char,
    system_j, system_j]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

theorem phase_mul (g h : T) (v : V) :
    phase Y (g*h) v = phase Y g ((L h).val v) * phase Y h v := by
  have e := (p).factor_law (S) (L g) (L h) v
  rw [← MulEquiv.apply_symm_apply (p).line ((p).factor _ _ _), BinarySymplectic.eval] at e
  simp only [phase, vector_mul, map_mul (L), map_mul ((p).form _)]
  rw [show ((p).form _ (((p).factor (S) (L g) (L h)).val.left)) = _ from e]
  have w := (L g).property ((L h).val v) (vector Y h)
  change (p).form ((L g * L h).val v) ((L g).val (vector Y h)) = _ at w
  rw [w, show (L g * L h).val v = (L g).val ((L h).val v) from rfl]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end CatLib.BinarySymplectic.Weil
