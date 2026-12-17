/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:05:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NeighborTwists

/-! # The linear part has no fixed vector for a single moving packet -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage TwistQuotient groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def stabilizes (ρ : Representation ℂ G V) (w : V) : Subgroup G where
  carrier := {g | ρ g w = w}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ρ (x*y) w = w
    rw [map_mul,End.mul_apply,show ρ y w = w from hy]; exact hx
  inv_mem' {x} hx := by
    change ρ x⁻¹ w = w
    have h := congrArg (ρ x⁻¹) (show ρ x w = w from hx)
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at h
    exact h.symm

theorem normal_invariants {ρ : Representation ℂ G V} (irr : ρ.IsIrreducible)
    (N : Subgroup G) [norm : N.Normal] (w : V) (nz : w ≠ 0)
    (fixed : N ≤ stabilizes ρ w) (x : V) : N ≤ stabilizes ρ x := by
  let L : Subrepresentation ρ := {
    toSubmodule := {
      carrier := {x | ∀ g ∈ N, ρ g x = x}
      zero_mem' := fun g _ => map_zero _
      add_mem' := fun {x y} hx hy g hg => by rw [map_add,hx g hg,hy g hg]
      smul_mem' := fun t x hx g hg => by rw [map_smul,hx g hg] }
    apply_mem_toSubmodule := by
      intro g x hx y hy
      have a := hx (g⁻¹*y*g) (norm.conj_mem' _ hy _)
      rw [← End.mul_apply,← map_mul,show y*g = g*(g⁻¹*y*g) by group,map_mul,End.mul_apply,a] }
  rcases eq_bot_or_eq_top L with e|e
  · have hw : w ∈ L := fun _ hg => fixed hg
    rw [e] at hw
    exact (nz hw).elim
  intro g hg
  exact (show x ∈ L.toSubmodule by rw [e]; trivial) g hg

variable {n r : ℕ} {S : Finset ℕ} {p q : S}
local notation "T" => bothEnds (S := S) n r

theorem packet_fixed_next (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (gap : CyclicGap p q) (w : B × ℂ) (last : w.2 = 0)
    (fixed : ∀ i, packetStep n r p q i ∈ stabilizes (homogeneous b) w) : w = 0 := by
  have := packet_normal_next ok gap hr
  have le : packet n r p q ≤ stabilizes B.ρ w.1 := by
    rw [packet,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    have e := congrArg Prod.fst (show homogeneous b (packetStep n r p q i) w = w from fixed i)
    change B.ρ _ w.1 - w.2 • b _ = w.1 at e
    rwa [last,zero_smul,sub_zero] at e
  refine Prod.ext ?_ last
  by_contra nz
  apply bad
  apply packet_detect_next B b ok size hb hr irr gap 0
  intro i
  obtain ⟨x,hx⟩ := local_edges B b ok size hb {i.val,p.val,q.val}
    (lt_of_le_of_lt Finset.card_le_three (by omega))
  have h (a : S) (ha : a.val ∈ ({i.val,p.val,q.val} : Finset ℕ)) : T i a ∈ fixesNegative b x := by
    rcases lt_trichotomy i a with l|l|l
    · rw [both_lt l]; exact hx _ _ l (by simp) ha
    · rw [l,both_self]; exact Subgroup.one_mem _
    rw [both_swap,both_lt l]; exact hx _ _ l ha (by simp)
  let g := packetStep n r p q i
  have e : B.ρ g x - x = b g := (fixesNegative b x).mul_mem (h p (by simp))
    ((fixesNegative b x).inv_mem (h q (by simp)))
  have t : B.ρ g x = x := normal_invariants irr _ _ nz le x (motion_mem i)
  change B.ρ g 0 - 0 = b g
  rw [← e,t,sub_self,map_zero,sub_zero]

theorem packet_fixed (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (gap : Gap p q) (w : B × ℂ) (last : w.2 = 0)
    (fixed : ∀ i, packetStep n r p q i ∈ stabilizes (homogeneous b) w) : w = 0 :=
  packet_fixed_next B hr ok size irr b hb bad (.inl gap) w last fixed

end CatLib.Frobenius.External.Chord
