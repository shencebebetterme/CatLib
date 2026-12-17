/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:45:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SliceSemisimple
public import CatLib.FusionCategory.Frobenius.FixedLift
public import Mathlib.GroupTheory.NoncommCoprod

/-! # Semisimplicity under a finite change of frame -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation Constituent Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G H K V : Type} [Group G] [Group H] [Group K] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V}

theorem finite_semisimple [Finite K] (q : G →* K) (i : H →* G)
    (cover : q.ker ≤ i.range) (ss : IsSemisimpleRepresentation (ρ.comp i)) :
    ρ.IsSemisimpleRepresentation := by
  constructor
  intro U
  let L : Subrepresentation (ρ.comp i) :=
    ⟨U.toSubmodule,fun g => U.apply_mem_toSubmodule (i g)⟩
  obtain ⟨p,hp,he⟩ := Constituent.split ss L
  let x : Module.End ℂ V := L.toSubmodule.subtype ∘ₗ p
  have h₁ (v : V) : x v ∈ U := (p v).property
  have h₂ (u : V) (hu : u ∈ U) : x u = u := congrArg Subtype.val (hp ⟨u,hu⟩)
  have shift (g : G) : ρ.linHom ρ g x - x ∈ changes U := by
    refine ⟨fun v => U.toSubmodule.sub_mem
      (U.apply_mem_toSubmodule g (h₁ (ρ g⁻¹ v))) (h₁ v),?_⟩
    intro u hu
    change ρ g (x (ρ g⁻¹ u)) - x u = 0
    rw [h₂ _ hu,h₂ _ (U.apply_mem_toSubmodule _ hu),← End.mul_apply,
      ← map_mul,mul_inv_cancel,map_one,End.one_apply,sub_self]
  have hx (g) (hg : q.rangeRestrict g = 1) : ρ.linHom ρ g x = x := by
    obtain ⟨a,rfl⟩ := cover (MonoidHom.mem_ker.mpr (congrArg Subtype.val hg))
    ext v
    change ρ (i a) (x (ρ (i a)⁻¹ v)) = x v
    have eq (w : V) : x (ρ (i a) w) = ρ (i a) (x w) := congrArg Subtype.val (he a w)
    rw [← eq,← End.mul_apply (ρ (i a)),← map_mul,mul_inv_cancel,map_one,End.one_apply]
  obtain ⟨y,⟨hy,hy'⟩,fixed⟩ := FixedLift.average q.rangeRestrict q.rangeRestrict_surjective
    (changes U) x shift hx
  have mem (v : V) : y v ∈ U := by
    have hh : y v - x v ∈ U := hy v
    have := U.toSubmodule.add_mem hh (h₁ v)
    rwa [sub_add_cancel] at this
  have ret (u : U.toSubmodule) : y u = u.val :=
    (sub_eq_zero.mp (show y u - x u = 0 from hy' u u.property)).trans (h₂ _ u.property)
  exact complement_of_retraction U y mem ret fixed

theorem graph_semisimple [FiniteDimensional ℂ V] {J : Type} [CommGroup J] [Finite J]
    (σ : Representation ℂ (H × J) V) (χ : H →* J)
    (ss : IsSemisimpleRepresentation (σ.comp (MonoidHom.inl H J))) :
    IsSemisimpleRepresentation (σ.comp ((MonoidHom.id H).prod χ)) := by
  have hs : σ.IsSemisimpleRepresentation := by
    apply finite_semisimple (MonoidHom.snd H J) (MonoidHom.inl H J) _ ss
    rintro ⟨a,b⟩ h
    change b = 1 at h
    exact ⟨a,by rw [h]; rfl⟩
  refine factor_semisimple hs _ ?_
  rintro ⟨a,b⟩
  exact ⟨a,(1,(χ a)⁻¹ * b),by simp,fun k => by simp [Commute,SemiconjBy,mul_comm]⟩

end CatLib.Frobenius.Boundary
