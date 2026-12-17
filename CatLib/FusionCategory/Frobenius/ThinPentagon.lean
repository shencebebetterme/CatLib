/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:02:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMotion

/-! # A rank-one obstruction from the five-point relation

Apply the relation at a primitive fixed by three of the five twists.
The other two move it to a vector fixed by both the first twist and the
product of its two commuting neighbors. This transfers one vanishing
product and forces another in one of the two orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

def Thin (A : M) : Prop := finrank ℂ (LinearMap.range A) ≤ 1

variable [FiniteDimensional ℂ V]

theorem Thin.kill {A P : M} (r : Thin A) {v : V} (hit : A v ≠ 0) (zero : P (A v) = 0) :
    P * A = 0 := by
  let u : LinearMap.range A := ⟨A v,v,rfl⟩
  have nu : u ≠ 0 := fun e => hit (congrArg Subtype.val e)
  let : Nontrivial (LinearMap.range A) := ⟨u,0,nu⟩
  have d : 0 < finrank ℂ (LinearMap.range A) := finrank_pos
  ext x
  obtain ⟨c,h⟩ := exists_smul_eq_of_finrank_eq_one (le_antisymm r d) nu
    (⟨A x,x,rfl⟩ : LinearMap.range A)
  change P (A x) = 0
  rw [← show c • A v = A x from congrArg Subtype.val h,map_smul,zero,smul_zero]

variable (ρ : Representation ℂ G V)

omit [FiniteDimensional ℂ V] in
theorem kill_apply {P A : M} (h : P * A = 0) (v : V) : P (A v) = 0 :=
  LinearMap.congr_fun h v

omit [FiniteDimensional ℂ V] in
theorem kill_fixed {P : M} {g : G} (h : P * (ρ g - 1) = 0) (v : V) : P (ρ g v) = P v := by
  have e := kill_apply h v
  rwa [LinearMap.sub_apply,End.one_apply,map_sub,sub_eq_zero] at e

omit [FiniteDimensional ℂ V] in
theorem kill_inv {P : M} {g : G} (h : P * (ρ g - 1) = 0) (v : V) : P (ρ g⁻¹ v) = P v := by
  have e := kill_fixed ρ h (ρ g⁻¹ v)
  rwa [← End.mul_apply (ρ g),← map_mul,mul_inv_cancel,map_one,End.one_apply,eq_comm] at e

namespace CyclicFive

variable {a b c d e : G} (p : CyclicFive a b c d e) {v : V}
    (va : (ρ a - 1) v = 0) (vc : (ρ c - 1) v = 0) (vd : (ρ d - 1) v = 0)
    (ac : (ρ a - 1) * (ρ c - 1) = 0) (ad : (ρ a - 1) * (ρ d - 1) = 0)
    (sq : ∀ w, (ρ a - 1) ((ρ a - 1) w) = 0 → (ρ a - 1) w = 0)

include p va vc vd ac ad sq

omit [FiniteDimensional ℂ V] in
theorem fixed :
    (ρ a - 1) (ρ b (ρ e⁻¹ v)) = 0 ∧ ρ d (ρ c (ρ b (ρ e⁻¹ v))) = ρ b (ρ e⁻¹ v) := by
  have inv (x : G) (z : (ρ x - 1) v = 0) : ρ x⁻¹ v = v := by
    have f := congrArg (ρ x⁻¹) (show ρ x v = v from sub_eq_zero.mp z)
    rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at f
  have f := LinearMap.congr_fun (congrArg ρ p.push) v
  simp only [map_mul ρ,End.mul_apply,inv a va,inv c vc,inv d vd] at f
  have h : (ρ a - 1) (ρ b (ρ e⁻¹ v)) = 0 := by
    apply sq
    change (ρ a - 1 : M) (ρ a (ρ b (ρ e⁻¹ v)) - ρ b (ρ e⁻¹ v)) = 0
    rw [f,map_sub,kill_fixed ρ ad,kill_fixed ρ ac,sub_self]
  exact ⟨h,f.symm.trans (sub_eq_zero.mp h)⟩

theorem transfer (be : (ρ b - 1) * (ρ e - 1) = 0)
    (rb : Thin (ρ b - 1)) (re : Thin (ρ e - 1))
    (vb : (ρ b - 1) v ≠ 0) (ve : (ρ e - 1) v ≠ 0) :
    (ρ a - 1) * (ρ b - 1) = 0 ↔ (ρ a - 1) * (ρ e - 1) = 0 := by
  have h := (fixed ρ p va vc vd ac ad sq).1
  constructor
  · intro ab
    rw [kill_fixed ρ ab] at h
    have ev : (ρ e - 1) (ρ e⁻¹ v) = v - ρ e⁻¹ v := by
      rw [LinearMap.sub_apply,End.one_apply,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,
        End.one_apply]
    apply re.kill (v := ρ e⁻¹ v)
    · rw [ev]
      intro z
      apply ve
      rw [LinearMap.sub_apply,End.one_apply,sub_eq_zero]
      conv_lhs => rw [sub_eq_zero.mp z,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    rw [ev,map_sub,va,h,sub_self]
  intro ae
  apply rb.kill vb
  have eq : ρ b (ρ e⁻¹ v) = (ρ b - 1) v + ρ e⁻¹ v := by
    rw [← kill_inv ρ be v,LinearMap.sub_apply,End.one_apply,sub_add_cancel]
  rwa [eq,map_add,kill_inv ρ ae,va,add_zero] at h

theorem one_way (be : (ρ b - 1) * (ρ e - 1) = 0)
    (ce : (ρ c - 1) * (ρ e - 1) = 0)
    (bd : (ρ b - 1) * (ρ d - 1) = 0)
    (rb : Thin (ρ b - 1)) (rc : Thin (ρ c - 1)) (vb : (ρ b - 1) v ≠ 0) :
    (ρ c - 1) * (ρ b - 1) = 0 ∨ (ρ b - 1) * (ρ c - 1) = 0 := by
  have h := congrArg (ρ b - 1 : M) (fixed ρ p va vc vd ac ad sq).2
  have eq : ρ b (ρ e⁻¹ v) = (ρ b - 1) v + ρ e⁻¹ v := by
    rw [← kill_inv ρ be v,LinearMap.sub_apply,End.one_apply,sub_add_cancel]
  have z : (ρ c - 1) (ρ b (ρ e⁻¹ v)) = (ρ c - 1) ((ρ b - 1) v) := by
    rw [eq,map_add,kill_inv ρ ce,vc,add_zero]
  rw [kill_fixed ρ bd] at h
  by_cases e : (ρ c - 1) ((ρ b - 1) v) = 0
  · exact .inl (rb.kill vb e)
  right
  apply rc.kill e
  rw [← z,LinearMap.sub_apply (ρ c) 1,End.one_apply,map_sub,h,sub_self]

end CyclicFive
end CatLib.Frobenius.External.Chord
