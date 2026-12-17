/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:48:07 +08:00
-/
module

public import CatLib.GroupTheory.AffineSymplecticClass
public import CatLib.GroupTheory.AffineSymplecticKernel

/-! # The affine pseudosymplectic group is not the affine symplectic group -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
open SemidirectProduct Isocategorical
namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic
local notation "G" => p.affine
local notation "A" => p.translations
variable [Finite V] (S : p.datum.System)
local notation "D" => p.datum
local notation "Q" => p.linearPart
local notation "X" => p.character

local notation "T" => S.Twist

def projection : (T) →* (Sp) :=
  MonoidHom.mk' (fun t => (S.label t).right) (by
    intro a b
    rw [S.label_mul,mul_right,show (S.correction _ _).val.right = 1 from
      (S.correction _ _).property,one_mul]
    rfl)

theorem kernel_abelian (a b : T) (h : p.projection S a = 1) (k : p.projection S b = 1) :
    a*b = b*a := by
  let x : (D).A := ⟨S.label a,h⟩
  let y : (D).A := ⟨S.label b,k⟩
  have ex : a = S.inclusion x := rfl
  have ey : b = S.inclusion y := rfl
  rw [ex,ey,← map_mul,← map_mul,mul_comm' x y]

theorem q_projection (t : T) : (D).q (S.label t) = Q (p.projection S t) := by
  let a := S.label t
  have e : (D).q (inl a.left) = 1 := (D).q_subgroup (p.line a.left)
  exact (congrArg (D).q (inl_left_mul_inr_right a).symm).trans
    ((map_mul _ _ _).trans ((congrArg (· * (D).q (inr a.right)) e).trans (one_mul _)))

theorem section_factor (s : (Sp) →* (T)) (e : ∀ g, p.projection S (s g) = g) :
    ∃ d : (Sp) → (D).A, ∀ g h, d (g*h) =
      p.factor S g h * ((D).action (Q g) (d h) * d g) := by
  let d (g : Sp) := p.line (S.label (s g)).left
  have eq (g : Sp) : S.label (s g) = (d g).val * inr g := by
    have t := inl_left_mul_inr_right (S.label (s g))
    rw [show (S.label (s g)).right = g from e g] at t
    exact t.symm
  refine ⟨d,fun g h => ?_⟩
  apply Subtype.ext
  refine mul_right_cancel (b := (inr (g*h) : G)) ?_
  rw [← eq,map_mul s,S.label_mul,p.q_projection,p.q_projection,e,e,eq,eq,
    Subgroup.coe_mul,mul_comm' ((D).action (Q g) (d h)) (d g),Subgroup.coe_mul,map_mul inr]
  have t : ((D).action (Q g) (d h)).val * inr g = inr g * (d h).val :=
    (D).action_mul (inr g) (d h)
  simp only [factor,mul_assoc]
  rw [← mul_assoc ((D).action (Q g) (d h)).val,t,mul_assoc]

theorem not_isomorphic (big : 4 < Nat.card V) : ¬ Nonempty ((G) ≃* (T)) := by
  rintro ⟨i⟩
  let f := (p.projection S).comp i.toMonoidHom
  have inj := p.injective_on_linear f (fun a b ha hb => i.injective (by
    rw [map_mul,map_mul]
    exact p.kernel_abelian S _ _ ha hb))
  let j := MulEquiv.ofBijective (f.comp inr)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  let s := i.toMonoidHom.comp (inr.comp j.symm.toMonoidHom)
  obtain ⟨d,hd⟩ := p.section_factor S s (fun g => j.apply_symm_apply g)
  exact p.nonsplit S big d hd

end BinarySymplectic
end CatLib
