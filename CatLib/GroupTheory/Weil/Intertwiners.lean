/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:43:32 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Action

/-! # The translation and symplectic operators in Etingof–Gelaki, Proposition 6.1 -/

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

local notation "S" => system Y
local notation "T" => APs Y
local notation "L" => BinarySymplectic.projection (hyperbolic Y) (system Y)

def translation : (V) →* (T) := (S).inclusion.comp (p).line.toMonoidHom

def linear (g : Sp) : T := (S).label.symm (inr g)

def defect (g h : Sp) : V := (p).line.symm ((p).factor (S) g h)

theorem defect_spec (g h : Sp) (v : V) :
    (p).form v (defect Y g h) =
      (S).z (Q g * Q h) (X v) / ((S).z (Q g) (X v) * (S).z (Q h) (X ((g⁻¹).val v))) := by
  rw [← BinarySymplectic.eval, defect, MulEquiv.apply_symm_apply, BinarySymplectic.factor,
    Datum.System.equation_two (S) (Q g) (Q h) (X v), ← map_inv (Q), BinarySymplectic.linear_char]

theorem split (t : T) : translation Y (vector Y t) * linear Y (L t) = t := by
  apply (S).label.injective
  rw [Datum.System.label_mul, show (S).label (translation Y _) = _ from
      (S).label_inclusion ((p).line (vector Y t)), Datum.q_subgroup,
    Datum.System.one_correction,Subgroup.coe_one,one_mul]
  exact inl_left_mul_inr_right _

theorem mixed (g : Sp) (v : V) :
    linear Y g * translation Y v = translation Y (g.val v) * linear Y g := by
  apply (S).label.injective
  rw [Datum.System.label_mul,Datum.System.label_mul,
    show (S).label (translation Y v) = _ from (S).label_inclusion ((p).line v),
    show (S).label (translation Y (g.val v)) = _ from (S).label_inclusion ((p).line (g.val v)),
    Datum.q_subgroup,Datum.q_subgroup,Datum.System.one_correction,Datum.System.correction_one,
    Subgroup.coe_one,one_mul,one_mul]
  exact ((D).action_mul (inr g) ((p).line v)).symm.trans (by
    change (MulAut.conjNormal (inr g) ((p).line v)).val * inr g = _
    rw [BinarySymplectic.conj_line]; rfl)

theorem linear_mul (g h : Sp) :
    linear Y g * linear Y h = translation Y (defect Y g h) * linear Y (g*h) := by
  apply (S).label.injective
  rw [Datum.System.label_mul,Datum.System.label_mul,
    show (S).label (translation Y _) = _ from (S).label_inclusion ((p).line (defect Y g h)),
    Datum.q_subgroup, Datum.System.one_correction, Subgroup.coe_one, one_mul, defect,
    MulEquiv.apply_symm_apply, linear, linear, linear, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,map_mul inr]
  rfl

theorem linear_defect (g h : Sp) :
    translation Y (defect Y g h) * (linear Y g * linear Y h) = linear Y (g*h) := by
  rw [linear_mul, ← mul_assoc, ← map_mul, (p).square, map_one, one_mul]

def shift (v : V) := lift Y (translation Y v)
def weil (g : Sp) := lift Y (linear Y g)

theorem shift_rho (v w : V) :
    (shift Y v).conjAlgEquiv ℂ (rho Y w) = ((p).form v w : ℂ) • rho Y w := by
  have e : L (translation Y v) = 1 := rfl
  rw [shift,lift_rho,phase,e,map_one,Datum.System.unit,one_mul]
  rw [(p).sym v w]
  rfl

theorem weil_rho (g : Sp) (v : V) :
    (weil Y g).conjAlgEquiv ℂ (rho Y v) =
      ((S).u (Q g) (X v) : ℂ) • rho Y (g.val v) := by
  rw [weil,lift_rho,phase,show vector Y (linear Y g) = 1 from rfl, map_one, mul_one]
  rfl

theorem intertwine (g : Sp) (v : V) :
    (weil Y g).conjAlgEquiv ℂ (((S).z (Q g) (X v) : ℂ) • rho Y ((g⁻¹).val v)) =
      rho Y v := by
  rw [map_smul, weil_rho, smul_smul, ← Units.val_mul, Datum.System.z, ← map_inv (Q),
    BinarySymplectic.linear_char, inv_mul_cancel, Units.val_one, one_smul]
  exact congrArg (rho Y) (g.val.apply_symm_apply v)

section
variable {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (P : G →* (Module.End ℂ U ≃ₐ[ℂ] Module.End ℂ U)) (A : G → U ≃ₗ[ℂ] U)
    (hA : ∀ g, (A g).conjAlgEquiv ℂ = P g)
include hA

theorem conjugate_swap (w x y z : G) (e : w*x=y*z) :
    ∃ c : ℂˣ, (A x).trans (A w) = c • (A z).trans (A y) := by
  apply (LinearEquiv.conjAlgEquiv_ext_iff' _ _).mp
  change (A w).conjAlgEquiv ℂ * (A x).conjAlgEquiv ℂ =
    (A y).conjAlgEquiv ℂ * (A z).conjAlgEquiv ℂ
  rw [hA,hA,hA,hA,← map_mul, ← map_mul,e]

theorem conjugate_three (w x y z : G) (e : w*(x*y)=z) :
    ∃ c : ℂˣ, A z = c • (((A y).trans (A x)).trans (A w)) := by
  apply (LinearEquiv.conjAlgEquiv_ext_iff' _ _).mp
  change (A z).conjAlgEquiv ℂ =
    (A w).conjAlgEquiv ℂ * ((A x).conjAlgEquiv ℂ * (A y).conjAlgEquiv ℂ)
  rw [hA,hA,hA,hA,← map_mul, ← map_mul,e]

end

theorem shift_mul (v w : V) :
    ∃ c : ℂˣ, (shift Y w).trans (shift Y v) = c • shift Y (v*w) := by
  unfold shift
  rw [map_mul]
  exact projective Y _ _

theorem weil_shift (g : Sp) (v : V) :
    ∃ c : ℂˣ, (shift Y v).trans (weil Y g) =
      c • (weil Y g).trans (shift Y (g.val v)) :=
  conjugate_swap (conjugation Y) (lift Y) (lift_spec Y) _ _ _ _ (mixed Y g v)

theorem weil_mul (g h : Sp) :
    ∃ c : ℂˣ, weil Y (g*h) =
      c • (((weil Y h).trans (weil Y g)).trans (shift Y (defect Y g h))) :=
  conjugate_three (conjugation Y) (lift Y) (lift_spec Y) _ _ _ _ (linear_defect Y g h)

theorem weil_split (t : T) :
    ∃ c : ℂˣ, (weil Y (L t)).trans (shift Y (vector Y t)) = c • lift Y t := by
  have h := projective Y (translation Y (vector Y t)) (linear Y (L t))
  rw [split] at h
  exact h

theorem unique (A B : (H) ≃ₗ[ℂ] (H))
    (h : ∀ v, A.conjAlgEquiv ℂ (rho Y v) = B.conjAlgEquiv ℂ (rho Y v)) :
    ∃ c : ℂˣ, A = c • B := by
  apply (LinearEquiv.conjAlgEquiv_ext_iff' _ _).mp
  have e : (A.conjAlgEquiv ℂ).toLinearMap = (B.conjAlgEquiv ℂ).toLinearMap := by
    apply (basis Y).ext
    intro v
    rw [basis_apply]
    exact h v
  exact AlgEquiv.ext fun f => LinearMap.congr_fun e f

theorem shift_unique (v : V) (A : (H) ≃ₗ[ℂ] (H))
    (h : ∀ w, A.conjAlgEquiv ℂ (rho Y w) = ((p).form v w : ℂ) • rho Y w) :
    ∃ c : ℂˣ, A = c • shift Y v :=
  unique Y _ _ fun w => (h w).trans (shift_rho Y v w).symm

theorem weil_unique (g : Sp) (A : (H) ≃ₗ[ℂ] (H))
    (h : ∀ v, A.conjAlgEquiv ℂ (((S).z (Q g) (X v) : ℂ) • rho Y ((g⁻¹).val v)) =
      rho Y v) :
    ∃ c : ℂˣ, A = c • weil Y g := by
  apply unique
  intro w
  obtain ⟨v,rfl⟩ := (g⁻¹).val.surjective w
  have e := (h v).trans (intertwine Y g v).symm
  rw [map_smul,map_smul] at e
  exact smul_right_injective _ (Units.ne_zero _) e

end CatLib.BinarySymplectic.Weil
