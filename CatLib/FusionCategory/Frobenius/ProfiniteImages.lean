/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:05:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerCompletion

/-! # A single profinite image from finite quotients of a finitely generated group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Images

open Topology
variable {G B : Type} [Group G] [Group B] [TopologicalSpace B]

abbrev Part (N : OpenNormalSubgroup B) := B ⧸ N.toSubgroup

def project (N : OpenNormalSubgroup B) : B →* Part N := QuotientGroup.mk' _

theorem projects (N : OpenNormalSubgroup B) : Surjective (project N) :=
  QuotientGroup.mk'_surjective _

theorem hom_finite (G D : Type) [Group G] [Group D] [Group.FG G] [Finite D] :
    Finite (G →* D) := by
  obtain ⟨s,hs,fin⟩ := (Group.fg_iff.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  apply Finite.of_injective (fun f : G →* D => fun x : s => f x.val)
  exact fun _ _ h => MonoidHom.eq_of_eqOn_dense hs fun x hx => congrFun h ⟨x,hx⟩

def lifts (G : Type) [Group G] (N : OpenNormalSubgroup B) : Set (G → B) :=
  {f | ∃ a : G →* Part N, Surjective a ∧ ∀ g, project N (f g) = a g}

variable [IsTopologicalGroup B] [CompactSpace B]

theorem closed [Group.FG G] (N : OpenNormalSubgroup B) :
    IsClosed (lifts G N) := by
  have : Finite (G →* Part N) := hom_finite _ _
  have e : lifts G N = ⋃ a ∈ {a : G →* Part N | Surjective a},
      ⋂ g, {f : G → B | project N (f g) = a g} := by
    ext
    simp [lifts]
  rw [e]
  refine (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_iInter fun g => ?_
  exact isClosed_eq ((QuotientGroup.continuous_mk (N := N.toSubgroup)).comp (continuous_apply g)) continuous_const

omit [IsTopologicalGroup B] [CompactSpace B] in
theorem refines {U N : OpenNormalSubgroup B} (h : U ≤ N) :
    lifts G U ⊆ lifts G N := by
  rintro f ⟨a,s,e⟩
  let d := QuotientGroup.map U.toSubgroup N.toSubgroup (MonoidHom.id B) h
  have onto : Surjective d := by
    intro b
    obtain ⟨b,rfl⟩ := projects N b
    exact ⟨project U b,rfl⟩
  refine ⟨d.comp a,onto.comp s,fun g => ?_⟩
  rw [MonoidHom.comp_apply,← e]
  rfl

variable [T2Space B] [TotallyDisconnectedSpace B]

theorem compatible [Group.FG G]
    (images : ∀ N : OpenNormalSubgroup B, ∃ a : G →* Part N, Surjective a) :
    ∃ f : G → B, ∀ N, f ∈ lifts G N := by
  have ne (N : OpenNormalSubgroup B) : (lifts G N).Nonempty := by
    obtain ⟨a,s⟩ := images N
    choose f hf using fun g => projects N (a g)
    exact ⟨f,a,s,hf⟩
  have d : Directed (· ⊇ ·) (lifts G (B := B)) :=
    fun U N => ⟨U ⊓ N,refines inf_le_left,refines inf_le_right⟩
  obtain ⟨N,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := B) isOpen_univ (mem_univ _)
  have : Nonempty (OpenNormalSubgroup B) := ⟨N⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    d ne (fun N => (closed N).isCompact) closed
  exact ⟨f,Set.mem_iInter.mp hf⟩

theorem separate {x y : B} (h : ∀ N : OpenNormalSubgroup B, project N x = project N y) :
    x = y := by
  by_contra e
  obtain ⟨N,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x⁻¹ * y)) (show 1 ≠ x⁻¹ * y from
      fun eq => e (inv_mul_eq_one.mp eq.symm))
  exact s (QuotientGroup.eq.mp (h N)) rfl

theorem dense [Group.FG G]
    (images : ∀ N : OpenNormalSubgroup B, ∃ a : G →* Part N, Surjective a) :
    ∃ f : G →* B, DenseRange f := by
  obtain ⟨f,hf⟩ := compatible images
  let a : G →* B := {
    toFun := f
    map_one' := separate fun N => by
      obtain ⟨g,_,e⟩ := hf N
      rw [e,map_one,map_one]
    map_mul' := fun x y => separate fun N => by
      obtain ⟨g,_,e⟩ := hf N
      rw [map_mul,e,e,e,map_mul] }
  refine ⟨a,fun x => mem_closure_iff.mpr fun U op hx => ?_⟩
  obtain ⟨N,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id : Continuous (fun y : B => x*y)))
    (show x*1 ∈ U from by simpa)
  obtain ⟨g,su,e⟩ := hf N
  obtain ⟨y,hy⟩ := su (project N x)
  have t : x * (x⁻¹ * f y) ∈ U := s (QuotientGroup.eq.mp ((e y).trans hy).symm)
  rw [mul_inv_cancel_left] at t
  exact ⟨f y,t,y,rfl⟩

theorem completion_surjection [Group.FG G]
    (images : ∀ N : OpenNormalSubgroup B, ∃ a : G →* Part N, Surjective a) :
    ∃ f : completion G →* B, Continuous f ∧ Surjective f := by
  obtain ⟨f,d⟩ := dense images
  obtain ⟨u,e⟩ := extend_compact f
  refine ⟨u.toMonoidHom,u.continuous,fun x => ?_⟩
  exact closure_minimal (s := Set.range f) (t := Set.range u)
    (by rintro _ ⟨g,rfl⟩; exact ⟨_,e g⟩) (isCompact_range u.continuous).isClosed (d x)

theorem power_surjection [Group.FG G] (S : Set G) (r : ℕ)
    (images : ∀ N : OpenNormalSubgroup B, ∃ a : G →* Part N,
      Surjective a ∧ ∀ g ∈ S, a g ^ r = 1) :
    ∃ f : geometric S r →* B, Continuous f ∧ Surjective f := by
  apply completion_surjection
  intro N
  obtain ⟨a,s,h⟩ := images N
  have le : TwistQuotient.relations S (fun _ => r) ≤ a.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    exact (map_pow a g _).trans (h g hg)
  refine ⟨QuotientGroup.lift _ a le,fun b => ?_⟩
  obtain ⟨y,rfl⟩ := s b
  exact ⟨(y : powerGroup S r),rfl⟩

end Images

end CatLib.Frobenius.External.Companion.Specialization
