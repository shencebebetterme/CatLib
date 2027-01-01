/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:07:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointQuotients

/-! # Compactness for prime-to-characteristic lifting problems -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Images

open Topology
variable {P B Q D G : Type} [Group P] [Group B] [Group Q] [Group D] [Group G]
  [TopologicalSpace P] [TopologicalSpace B] {p : ℕ}

/-- All lifting problems above the specified finite quotient are solvable. -/
def solutions (p : ℕ) (P : Type) [Group P] [TopologicalSpace P]
    (N : OpenNormalSubgroup B) : Set (P → B) :=
  {s | ∃ a : P →ₜ* Part N, Surjective a ∧ Gives p B a.toMonoidHom ∧
    ∀ x, project N (s x) = a x}

variable [IsTopologicalGroup B] [CompactSpace B]

theorem closed_solutions [Group.FG G] {u : G →* P}
    (d : DenseRange u) (N : OpenNormalSubgroup B) : IsClosed (solutions p P N) := by
  have : Finite (P →ₜ* Part N) := finite_maps d
  have e : solutions p P N = ⋃ a ∈ {a : P →ₜ* Part N |
      Surjective a ∧ Gives p B a.toMonoidHom}, ⋂ x, {s : P → B | project N (s x) = a x} := by
    ext
    simp [solutions,and_assoc]
  rw [e]
  refine (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_iInter fun x => ?_
  exact isClosed_eq ((QuotientGroup.continuous_mk (N := N.toSubgroup)).comp (continuous_apply x))
    continuous_const

omit [CompactSpace B] in
theorem solutions_mono {U N : OpenNormalSubgroup B} (h : U ≤ N) :
    solutions p P U ⊆ solutions p P N := by
  rintro s ⟨a,sur,b,e⟩
  let d := QuotientGroup.map U.toSubgroup N.toSubgroup (MonoidHom.id B) h
  have onto : Surjective d := by
    intro x
    obtain ⟨x,rfl⟩ := projects N x
    exact ⟨project U x,rfl⟩
  have c : Continuous d := continuous_of_discreteTopology
  refine ⟨⟨d.comp a.toMonoidHom,c.comp a.continuous⟩,onto.comp sur,b.weaken ?_,fun x => ?_⟩
  · intro x hx
    exact (congrArg d (show a x = 1 from hx)).trans (map_one _)
  change _ = d (a x)
  rw [← e]
  rfl

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
    [TotallyDisconnectedSpace B] [T2Space B]

/-- Compactness retains a decreasing family of closed marking conditions. -/
theorem covers_with_markings [Group.FG G] {u : G →* P}
    (d : DenseRange u) (hp : p.Prime)
    (R : OpenNormalSubgroup B → Set (P → B))
    (cl : ∀ N, IsClosed (R N)) (mono : ∀ {U N}, U ≤ N → R U ⊆ R N)
    (ne : ∀ N, (solutions p P N ∩ R N).Nonempty) :
    ∃ s : P →* B, Continuous s ∧ Surjective s ∧ OnCovers p s ∧ ∀ N, (s : P → B) ∈ R N := by
  have dir : Directed (· ⊇ ·) fun N => solutions p P N ∩ R N :=
    fun U N => ⟨U ⊓ N,inter_subset_inter (solutions_mono inf_le_left) (mono inf_le_left),
      inter_subset_inter (solutions_mono inf_le_right) (mono inf_le_right)⟩
  have closed (N) := (closed_solutions (p := p) d N).inter (cl N)
  obtain ⟨N,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := B) isOpen_univ (mem_univ _)
  have : Nonempty (OpenNormalSubgroup B) := ⟨N⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    dir ne (fun N => (closed N).isCompact) closed
  choose a s g e using fun N => (show f ∈ solutions p P N from (mem_iInter.mp hf N).1)
  let t : P →* B := {
    toFun := f
    map_one' := separate fun W => by rw [e,map_one,map_one]
    map_mul' := fun x y => separate fun W => by rw [map_mul,e,e,e,map_mul] }
  have cont : Continuous t := by
    apply continuous_of_continuousAt_one
    intro S hS
    rw [map_one] at hS
    obtain ⟨V,sub,op,m⟩ := mem_nhds_iff.mp hS
    obtain ⟨W,inc⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op m
    have o : IsOpen {x | a W x = 1} := (isOpen_discrete {(1 : Part W)}).preimage (a W).continuous
    change t ⁻¹' S ∈ 𝓝 (1 : P)
    exact Filter.mem_of_superset (o.mem_nhds (map_one (a W))) fun x hx =>
      sub (inc ((QuotientGroup.eq_one_iff _).mp ((e W x).trans hx)))
  have sur : Surjective t := by
    intro x
    apply (isCompact_range cont).isClosed.closure_subset
    apply mem_closure_iff.mpr
    intro U op hx
    obtain ⟨W,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (op.preimage (continuous_const.mul continuous_id : Continuous (fun y : B => x*y)))
      (show x*1 ∈ U from by simpa)
    obtain ⟨y,hy⟩ := s W (project W x)
    have v : x * (x⁻¹ * f y) ∈ U := sub (QuotientGroup.eq.mp ((e W y).trans hy).symm)
    rw [mul_inv_cancel_left] at v
    exact ⟨f y,v,y,rfl⟩
  refine ⟨t,cont,sur,onCovers d hp t cont sur fun W => (g W).weaken ?_,
    fun N => (mem_iInter.mp hf N).2⟩
  exact fun x hx => (e W x).trans hx

theorem covers_of_finite [Group.FG G] {u : G →* P}
    (d : DenseRange u) (hp : p.Prime)
    (h : ∀ N : OpenNormalSubgroup B, ∃ a : P →* Part N, Continuous a ∧
      Surjective a ∧ Gives p B a) :
    ∃ s : P →* B, Continuous s ∧ Surjective s ∧ OnCovers p s := by
  have ne (N : OpenNormalSubgroup B) : (solutions p P N).Nonempty := by
    obtain ⟨a,c,s,g⟩ := h N
    choose f hf using fun x => projects N (a x)
    exact ⟨f,⟨a,c⟩,s,g,hf⟩
  obtain ⟨t,c,s,h,_⟩ := covers_with_markings (B := B) d hp (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => Subset.rfl) (fun N => by simpa using ne N)
  exact ⟨t,c,s,h⟩

end Images

end CatLib.Frobenius.External.Companion.Specialization
