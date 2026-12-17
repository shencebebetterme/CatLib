/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:02:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketDetectionNormal
public import CatLib.FusionCategory.Frobenius.AffineIrreducible

/-! # Centralizers in the affine image of a nontrivial class

A normal subgroup acting nontrivially has full affine support.
The fixed points of a commuting element would form an invariant
affine subspace, so a commuting element with a fixed point is trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Boundary groupCohomology TwistQuotient Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G : Type} [Group G] {B : Rep.{0} ℂ G} (b : cocycles₁ B)

theorem send_one (g : G) (h : ∀ x : B, transform b g x = x) : send b g = 1 := by
  have z : b g = 0 := by
    have e : B.ρ g 0 - b g = 0 := h 0
    rwa [map_zero,zero_sub,neg_eq_zero] at e
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply LinearMap.ext
    intro x
    have e : B.ρ g x - b g = x := h x
    rwa [z,sub_zero] at e
  exact Equiv.ext h

theorem finite_fixed {g : G} (fin : IsOfFinOrder g) : ∃ x : B, transform b g x = x := by
  let H := Subgroup.zpowers g
  let : Finite H := fin.finite_zpowers
  obtain ⟨x,h⟩ := (trivialAlong_iff b H.subtype).mpr (finite_vanishing (restrict b H.subtype))
  have e : B.ρ g x - x = b g := h ⟨g,Subgroup.mem_zpowers _⟩
  exact ⟨x,show B.ρ g x - b g = x by rw [← e,sub_sub_cancel]⟩

theorem centralizer_fixed [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    (bad : H1π B b ≠ 0) (M : Subgroup (Image b)) [M.Normal] (ne : M ≠ ⊥)
    (g : G) (comm : ∀ m ∈ M, Commute (send b g) m)
    (x : B) (fix : transform b g x = x) : send b g = 1 := by
  let N := M.comap (send b)
  have no : ¬ ∃ v : B, N ≤ fixesNegative b v := by
    rintro ⟨v,h⟩
    apply ne
    apply bot_unique
    intro m hm
    obtain ⟨t,rfl⟩ := onto b m
    apply send_one b
    intro y
    have a : B.ρ t y - y = b t := Chord.normal_fixed irr b bad N v h y hm
    change B.ρ t y - b t = y
    rw [← a,sub_sub_cancel]
  let K : Subrepresentation (part B N) := {
    toSubmodule := LinearMap.ker (B.ρ g - 1)
    apply_mem_toSubmodule := by
      intro a v hv
      have c : Commute (B.ρ g) (B.ρ a.val) := (comm _ a.property).map (linear b)
      change B.ρ g (B.ρ a.val v) - B.ρ a.val v = 0
      rw [← End.mul_apply,c.eq,End.mul_apply,sub_eq_zero.mp (show B.ρ g v - v = 0 from hv),sub_self] }
  have top : K = ⊤ := by
    apply full_support b N irr no
    refine ⟨x,fun a => ?_⟩
    have c : Commute (transform b g) (transform b a.val) := (comm _ a.property).map (motion b)
    change B.ρ g (transform b a.val x - x) - (transform b a.val x - x) = 0
    rw [← difference,← Equiv.Perm.mul_apply,c.eq,Equiv.Perm.mul_apply,fix,sub_self]
  apply send_one b
  intro y
  have u : B.ρ g (y-x) - (y-x) = 0 := (show y-x ∈ K.toSubmodule by rw [top]; trivial)
  rw [← difference,fix,sub_sub_sub_cancel_right] at u
  exact sub_eq_zero.mp u

end CatLib.Frobenius.External.AffineImage
