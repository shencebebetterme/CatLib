/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:07:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompatibleQuotients

/-! # A finite criterion on the discrete group for specialization on all covers -/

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

/-- Finite extensions tested over a particular discrete image. -/
def Extends (p : ℕ) (B : Type) [Group B] [TopologicalSpace B] (S : Set G) (r : ℕ)
    (a : G →* Q) : Prop :=
  ∀ (D : Type) [Group D] [Finite D] (f : G →* D),
    Surjective f → (∀ x ∈ S, f x ^ r = 1) → ¬ p ∣ Nat.card (a.ker.map f) →
    ∃ g : B →* D, IsOpen (g.ker : Set B) ∧ Surjective g

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]

theorem relative_order [TopologicalSpace D] [Finite D] [DiscreteTopology D]
    [TopologicalSpace Q] [T2Space Q] (hp : p.Prime)
    (a : P →* Q) (c : Continuous a)
    (f : P →* D) (cf : Continuous f) (k : ∀ x ∈ a.ker, Primary p x → f x = 1) :
    ¬ p ∣ Nat.card (a.ker.map f) := by
  intro div
  have : Fact p.Prime := ⟨hp⟩
  have cl : IsClosed (a.ker : Set P) := isClosed_eq c continuous_const
  have : CompactSpace a.ker := isCompact_iff_compactSpace.mp cl.isCompact
  have : IsTopologicalGroup D := inferInstance
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p div
  have t : Primary p y := by
    apply (primary_iff _).mpr
    intro N
    exact ⟨1,by rw [pow_one,← hy,pow_orderOf_eq_one]; exact N.one_mem⟩
  obtain ⟨x,m,e⟩ := y.property
  have z : Primary p ((f.comp a.ker.subtype) ⟨x,m⟩) := by
    change Primary p (f x)
    rw [e]
    exact t.map (a.ker.map f).subtype continuous_subtype_val
  obtain ⟨w,hw,u⟩ := Primary.lift (s := f.comp a.ker.subtype) (g := ⟨x,m⟩) hp (cf.comp continuous_subtype_val) z
  have one : y = 1 := Subtype.ext (e.symm.trans (u.symm.trans
    (k w w.property (hw.map a.ker.subtype continuous_subtype_val))))
  rw [one,orderOf_one] at hy
  exact hp.ne_one hy.symm

omit [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] in
theorem continuous_discrete [TopologicalSpace D] {g : P →* D} (o : IsOpen (g.ker : Set P)) :
    Continuous g := by
  have v : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have u := (o.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id)).mem_nhds
      (show x⁻¹ * x ∈ g.ker by rw [inv_mul_cancel]; exact g.ker.one_mem)
    filter_upwards [u] with y hy
    exact (inv_mul_eq_one.mp (by rw [← map_inv,← map_mul]; exact hy)).symm
  exact v.continuous

variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]

theorem power_covers [Group.FG G] (hp : p.Prime) (S : Set G) (r : ℕ)
    (h : ∀ N : OpenNormalSubgroup B, ∃ a : G →* Part N, Surjective a ∧
      (∀ x ∈ S, a x ^ r = 1) ∧ Extends p B S r a) :
    ∃ s : geometric S r →* B, Continuous s ∧ Surjective s ∧ OnCovers p s := by
  apply covers_of_finite (project_dense S r) hp
  intro N
  obtain ⟨a,s,u,t⟩ := h N
  have le : TwistQuotient.relations S (fun _ => r) ≤ a.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    exact (map_pow a g _).trans (u g hg)
  obtain ⟨v,hv⟩ := extend_compact (QuotientGroup.lift _ a le)
  have e (x : G) : v (Companion.project S r x) = a x := hv (x : powerGroup S r)
  refine ⟨v.toMonoidHom,v.continuous,fun b => ?_,?_⟩
  · obtain ⟨x,rfl⟩ := s b
    exact ⟨_,e x⟩
  intro D _ _ _ _ f c sur k
  have onto : Surjective (f.comp (Companion.project S r)) := by
    have d : DenseRange (f.comp (Companion.project S r)) := sur.denseRange.comp (project_dense S r) c
    exact fun x => (isClosed_discrete (Set.range (f.comp (Companion.project S r)))).closure_subset (d x)
  obtain ⟨g,op,sur⟩ := t D _ onto (fun x hx => by
    rw [MonoidHom.comp_apply,← map_pow,← map_pow,project_power _ _ hx,map_one]) (fun m =>
      relative_order hp v.toMonoidHom v.continuous f c k
        (m.trans (Subgroup.card_dvd_of_le (by
          rintro _ ⟨x,m,rfl⟩
          exact ⟨_,(e x).trans m,rfl⟩))))
  exact ⟨g,continuous_discrete op,sur⟩

end Images

end CatLib.Frobenius.External.Companion.Specialization
