/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:18:22 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalDatum
public import CatLib.TensorCategory.Extension.TwistedTwo

/-! # Transgression of an invariant alternating form

The coefficient defect of two consecutive translations is a character.
Duality gives the element of the abelian subgroup in equation (2) of
Etingof–Gelaki, *Isocategorical groups*.
-/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
namespace System
variable {D} (S : D.System)
open Additive

theorem u_mul (x : K) (χ ψ : W) :
    S.u x (χ*ψ) = S.j (D.act x χ) (D.act x ψ) / S.j χ ψ * (S.u x χ * S.u x ψ) :=
  div_eq_iff_eq_mul.mp (S.law x χ ψ)

def defect (x y : K) : (W) →* ℂˣ :=
  MonoidHom.mk' (fun χ => S.u x (D.act y χ) * S.u y χ / S.u (x*y) χ) (by
    intro χ ψ
    rw [map_mul, u_mul, u_mul, u_mul, map_mul D.act, MulAut.mul_apply, MulAut.mul_apply]
    apply ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel)

theorem act_comp (x y : K) (χ : W) :
    D.act (x*y) χ = D.act x (D.act y χ) := by rw [map_mul]; rfl

variable [Finite G]

/-- The group element compensating for the failure of the scalar lifts
to respect composition. -/
def correction (x y : K) : D.A :=
  D.action (x*y) (CommGroup.monoidHomMonoidHomEquiv D.A ℂ (S.defect x y))

theorem correction_spec (x y : K) (χ : W) :
    D.act (x*y) χ (S.correction x y) = S.u x (D.act y χ) * S.u y χ / S.u (x*y) χ := by
  unfold correction
  rw [act_apply, CommGroup.apply_monoidHomMonoidHomEquiv]
  rfl

variable (D) in
theorem character_ext (x : K) {a c : D.A}
    (e : ∀ χ : W, D.act x χ a = D.act x χ c) : a = c := by
  apply (CommGroup.forall_apply_eq_apply_iff D.A (M := ℂ)).mp
  intro ψ
  obtain ⟨χ,rfl⟩ := (D.act x).surjective ψ
  exact e χ

@[simp] theorem correction_one (x : K) : S.correction x 1 = 1 := by
  apply character_ext D (x*1)
  intro χ
  rw [correction_spec, S.unit, map_one, mul_one,mul_one,map_one]
  exact div_self' _

@[simp] theorem one_correction (x : K) : S.correction 1 x = 1 := by
  apply character_ext D (1*x)
  intro χ
  rw [correction_spec,S.unit,one_mul,one_mul,map_one,div_self']

theorem cocycle : IsTwistedTwoCocycle D.action S.correction := by
  intro x y z
  apply character_ext D (x*y*z)
  intro χ
  rw [map_mul (D.act (x*y*z) χ), map_mul (D.act (x*y*z) χ), correction_spec, act_comp (x*y), correction_spec,
    ← act_comp (x*y) z, mul_assoc x y z, act_comp x, act_apply, correction_spec,
    ← act_comp x (y*z), correction_spec, act_comp y]
  apply ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

/-- The normalized cochains in target coordinates. -/
def z (x : K) (χ : W) := (S.u x (D.act x⁻¹ χ))⁻¹

theorem equation_two (x y : K) (χ : W) :
    χ (S.correction x y) = S.z (x*y) χ / (S.z x χ * S.z y (D.act x⁻¹ χ)) := by
  obtain ⟨ψ,rfl⟩ := (D.act (x*y)).surjective χ
  rw [correction_spec]
  have inv (x : K) (ρ : W) : D.act x⁻¹ (D.act x ρ) = ρ := by rw [← act_comp,inv_mul_cancel,map_one]; rfl
  unfold z
  rw [inv,act_comp,inv,inv]
  apply ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_inv]
  abel

end System
end Datum
end CatLib.Isocategorical
