/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:17:23 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Sign
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! # The quaternionic representation orbit is a singleton -/

@[expose] public section
noncomputable section
namespace CatLib.QuaternionEight
open QuaternionGroup CategoryTheory TwistedGradedVec SubgroupDatum DoubleTriple FusionCenter
open scoped IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
local notation "Q" => QuaternionGroup 2
local notation "z" => (a 2 : QuaternionGroup 2)
local notation "h₀" => trivialTwist k (QuaternionGroup 2)

theorem involutions (g : Q) : g*g=1 ↔ g=1 ∨ g=z := by
  cases g with
  | a i | xa i => fin_cases i <;> decide

theorem squares (g : Q) : g*g=1 ∨ g*g=z := by
  cases g with
  | a i | xa i => fin_cases i <;> decide

theorem commute (u v : Q) (n : u*u ≠ 1) (e : u*v=v*u) :
    v=1 ∨ v=u ∨ v=u*u ∨ v=u⁻¹ := by
  revert n e
  cases u with
  | a i | xa i =>
    cases v with
    | a j | xa j => fin_cases i <;> fin_cases j <;> decide

variable (H : Subgroup (QuaternionGroup 2)) [IsMulCommutative H]

theorem abelian_cyclic : IsCyclic H := by
  by_cases t : ∃ x ∈ H, x*x ≠ 1
  · obtain ⟨x,hx,n⟩ := t
    apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers x)
    intro y hy
    have h := Subgroup.mem_zpowers x
    rcases commute x y n (congrArg Subtype.val (mul_comm (⟨x,hx⟩ : H) ⟨y,hy⟩)) with rfl|rfl|rfl|rfl
    · exact Subgroup.one_mem _
    · exact h
    · exact Subgroup.mul_mem _ h h
    · exact Subgroup.inv_mem _ h
  · apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers z)
    intro x hx
    rcases (involutions x).mp (by_contra fun hn => t ⟨x,hx,hn⟩) with rfl|rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

theorem abelian_proper : H ≠ ⊤ := by
  intro h
  have e (x y : Q) : x*y=y*x :=
    congrArg Subtype.val (mul_comm (⟨x,by rw [h]; trivial⟩ : H) ⟨y,by rw [h]; trivial⟩)
  exact (by decide : (a 1 : Q)*xa 0 ≠ xa 0*a 1) (e _ _)

theorem small : Nat.card {g : Q // g*g=1} ≤ 2 := by
  let f (g : {g : Q // g*g=1}) := decide (g.val=1)
  refine le_trans (b := Nat.card Bool) ?_ (by simp)
  apply Nat.card_le_card_of_injective f
  rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
  change decide (x=1) = decide (y=1) at eq
  rcases (involutions x).mp hx with rfl|rfl <;>
    rcases (involutions y).mp hy with rfl|rfl <;> first | rfl | exact absurd eq (by decide)

variable [H.Normal]
theorem diagonal_trivial (s : RepCopy ((diagonal kˣ H).subcategory (h₀))) : H = ⊥ := by
  by_contra ne
  have := H.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨⟨x,hx⟩,n⟩ := exists_ne (1 : H)
  have nx : x ≠ 1 := fun e => n (Subtype.ext e)
  have hz : z ∈ H := by
    rcases squares x with h|h
    · rwa [← ((involutions x).mp h).resolve_left nx]
    · rw [← h]; exact H.mul_mem hx hx
  have sq (g : Q) : g*g ∈ H := (squares g).elim
    (fun e => e.symm ▸ H.one_mem) (fun e => e.symm ▸ hz)
  suffices h : H.index * 2 ≤ Nat.card {g : Q // g*g=1} by
    have := Subgroup.one_lt_index_of_ne_top (abelian_proper H)
    have := h.trans small
    omega
  by_cases t : ∃ y ∈ H, y*y ≠ 1
  · refine GradedVec.Total.sign_bound H s sq (fun a => a*a=1) (one_mul _) ?_ ?_ t
    · intro u hu v hv
      have c : u*v=v*u := congrArg Subtype.val (mul_comm (⟨u,hu⟩ : H) ⟨v,hv⟩)
      rw [mul_assoc,← mul_assoc v,c.symm,mul_assoc u v,← mul_assoc]
      rcases squares u with e|e <;> rcases squares v with f|f <;> rw [e,f] <;> decide
    · intro g b; rw [← map_mul,map_eq_one_iff _ (MulEquiv.injective _)]
  · refine GradedVec.Total.sign_bound H s sq (fun a => a=1) rfl ?_ ?_ ⟨x,hx,nx⟩
    · intro u hu v hv
      rcases (involutions u).mp (by_contra fun n => t ⟨u,hu,n⟩) with rfl|rfl <;>
        rcases (involutions v).mp (by_contra fun n => t ⟨v,hv,n⟩) with rfl|rfl <;> decide
    · intro g b; exact map_eq_one_iff _ (MulEquiv.injective _)

end CatLib.QuaternionEight