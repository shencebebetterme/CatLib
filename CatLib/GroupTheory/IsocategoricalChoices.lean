/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:38:44 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalGroup

/-! # Independence of choices in the Etingof–Gelaki construction -/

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
variable (T : D.System) [Finite G]
open Additive

omit [Finite G] in
theorem scalar_change :
    ∃ f : (W) → ℂˣ, ∀ χ ψ, f (χ*ψ) = S.j χ ψ / T.j χ ψ * (f χ * f ψ) := by
  let := rootableByUnitsOfIsAlgClosed ℂ
  let l (χ ψ : W) := S.j χ ψ / T.j χ ψ
  have sym (χ ψ : W) : l χ ψ = l ψ χ := by
    have h := (S.skew χ ψ).symm.trans (T.skew χ ψ)
    unfold l
    rw [div_eq_div_iff_mul_eq_mul] at h ⊢
    exact (mul_comm _ _).trans h.symm
  obtain ⟨f,t⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric l (by
    intro χ ψ ρ
    simp only [l,map_mul,MonoidHom.mul_apply]
    rw [div_mul_div_comm,div_mul_div_comm]
    simp only [mul_comm,mul_left_comm]) sym
  exact ⟨f,fun χ ψ => div_eq_iff_eq_mul.mp (t χ ψ).symm⟩

theorem class_independent : S.cocycle.cohomologyClass = T.cocycle.cohomologyClass := by
  obtain ⟨f,h⟩ := S.scalar_change T
  let r (x : K) (χ : W) := S.u x χ / T.u x χ * (f χ / f (D.act x χ))
  have law (x : K) (χ ψ : W) : r x (χ*ψ) = r x χ * r x ψ := by
    unfold r
    rw [u_mul,u_mul,h,map_mul,h]
    apply ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  let d (x : K) := D.action x (CommGroup.monoidHomMonoidHomEquiv D.A ℂ
    (MonoidHom.mk' (r x) (law x)))
  have e (x : K) (χ : W) : D.act x χ (d x) = r x χ := by
    unfold d
    rw [act_apply, CommGroup.apply_monoidHomMonoidHomEquiv]
    rfl
  apply (S.cocycle.cohomologyClass_eq_iff T.cocycle).mpr
  refine ⟨d,fun x y => ?_⟩
  apply character_ext D (x*y)
  intro χ
  rw [map_mul (D.act (x*y) χ),map_mul (D.act (x*y) χ),map_mul (D.act (x*y) χ),
    correction_spec,correction_spec,e,act_comp,act_apply,e,e]
  unfold r
  rw [act_comp]
  apply ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem group_independent : Nonempty (S.Twist ≃* T.Twist) := by
  obtain ⟨d,hd⟩ := (S.cocycle.cohomologyClass_eq_iff T.cocycle).mp (S.class_independent T)
  let f (x : S.Twist) := T.label.symm ((d (D.q (S.label x))).val * S.label x)
  have ef (x : S.Twist) : T.label (f x) = (d (D.q (S.label x))).val * S.label x :=
    T.label.apply_symm_apply _
  have qf (x : S.Twist) : D.q (T.label (f x)) = D.q (S.label x) := by
    rw [ef,map_mul,q_subgroup,one_mul]
  have inj : Function.Injective f := by
    intro x y h
    have t := (qf x).symm.trans ((congrArg (fun a => D.q (T.label a)) h).trans (qf y))
    have a := congrArg T.label h
    rw [ef,ef,t] at a
    exact S.label.injective (mul_left_cancel a)
  refine ⟨⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj,S.card.trans T.card.symm⟩),fun x y => ?_⟩⟩
  change f (x*y) = f x * f y
  apply T.label.injective
  let a := D.q (S.label x)
  let c := D.q (S.label y)
  rw [ef,q_mul,label_mul,label_mul,qf,qf,ef,ef,← mul_assoc (d (a*c)).val,
    ← Subgroup.coe_mul,mul_comm (d (a*c)),hd,mul_comm (D.action a (d c)),
    Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc,mul_assoc,mul_assoc,
    ← mul_assoc (D.action a (d c)).val,action_mul]
  simp only [mul_assoc]
  rfl

end System
end Datum
end CatLib.Isocategorical
