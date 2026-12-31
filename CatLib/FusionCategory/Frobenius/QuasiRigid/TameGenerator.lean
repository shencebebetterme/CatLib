/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:36:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.CyclicTameQuotients
public import CatLib.FusionCategory.Frobenius.PrimeToQuotient

/-! # A single generator modulo wild inertia

Choose a generator in every finite tame quotient. Compactness gives
a common lift. This also controls cocycle zero sets, which need not
be normal.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

open Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] {p r : ℕ}

/-- A single element controls every closed subgroup containing the wild part. -/
def TameGenerator (p : ℕ) {G : Type} [Group G] [TopologicalSpace G]
    (I : Subgroup G) (x : G) : Prop :=
  x ∈ I ∧ ∀ L : Subgroup G, IsClosed (L : Set G) →
    (∀ y ∈ I, Primary p y → y ∈ L) → x ∈ L → I ≤ L

theorem compact_generator
    (cy : ∀ H : OpenNormalSubgroup G, IsCyclic (G ⧸ H.toSubgroup)) :
    ∃ x : G, Dense (Subgroup.zpowers x : Set G) := by
  let f (H : OpenNormalSubgroup G) := QuotientGroup.mk' H.toSubgroup
  have c (H) : Continuous (f H) := QuotientGroup.continuous_mk
  let D (H) := {x | ∀ g, f H g ∈ Subgroup.zpowers (f H x)}
  have ne (H : OpenNormalSubgroup G) : (D H).Nonempty := by
    have := cy H
    obtain ⟨t,k⟩ := IsCyclic.exists_generator (α := G ⧸ H.toSubgroup)
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ t
    exact ⟨x,fun g => k _⟩
  have cl (H) : IsClosed (D H) := by
    have : DiscreteTopology (G ⧸ H.toSubgroup) := QuotientGroup.discreteTopology H.isOpen
    exact (isClosed_discrete {a | ∀ g, f H g ∈ Subgroup.zpowers a}).preimage (c H)
  have mono {H L : OpenNormalSubgroup G} (hl : H ≤ L) : D H ⊆ D L := by
    intro x m g
    obtain ⟨n,e⟩ := Subgroup.mem_zpowers_iff.mp (m g)
    rw [← map_zpow] at e
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,by
      rw [← map_zpow]; exact QuotientGroup.eq.mpr (hl (QuotientGroup.eq.mp e))⟩
  have d : Directed (· ⊇ ·) D := fun H L => ⟨H ⊓ L,mono inf_le_left,mono inf_le_right⟩
  obtain ⟨H,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) isOpen_univ (mem_univ _)
  have : Nonempty (OpenNormalSubgroup G) := ⟨H⟩
  obtain ⟨x,m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    d ne (fun J => (cl J).isCompact) cl
  refine ⟨x,fun g => mem_closure_iff.mpr ?_⟩
  intro U o gu
  obtain ⟨L,l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.preimage (continuous_const (y := g) |>.mul continuous_id)) (show g * 1 ∈ U by simpa)
  obtain ⟨n,e⟩ := Subgroup.mem_zpowers_iff.mp ((show x ∈ D L from mem_iInter.mp m L) g)
  rw [← map_zpow] at e
  have u : g * (g⁻¹ * x^n) ∈ U := l (QuotientGroup.eq.mp e.symm)
  rw [mul_inv_cancel_left] at u
  exact ⟨_,u,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩

theorem PrimarySpans.dense (h : PrimarySpans p G) :
    ∃ x : G, Dense (Subgroup.zpowers (primeToMap G p x) : Set (primeToGroup G p)) := by
  suffices ∃ y : primeToGroup G p, Dense (Subgroup.zpowers y : Set (primeToGroup G p)) by
    obtain ⟨y,a⟩ := this
    obtain ⟨x,rfl⟩ := primeToMap_surjective y
    exact ⟨x,a⟩
  apply compact_generator
  intro H
  let f := QuotientGroup.mk' H.toSubgroup
  have : DiscreteTopology (primeToGroup G p ⧸ H.toSubgroup) :=
    QuotientGroup.discreteTopology H.isOpen
  refine h.cyclic (f := f.comp (primeToMap G p))
    (QuotientGroup.continuous_mk.comp primeToMap_continuous)
    ((QuotientGroup.mk'_surjective _).comp primeToMap_surjective) ?_
  exact fun x a => by rw [MonoidHom.comp_apply,a.killed,map_one]

omit [CompactSpace G] [T2Space G] in
theorem PrimarySpans.generator {I : Subgroup G} [CompactSpace I] [T2Space I]
    (h : PrimarySpans p I) : ∃ x : G, TameGenerator p I x := by
  obtain ⟨x,d⟩ := h.dense
  refine ⟨x.val,x.property,?_⟩
  intro L cl kill m g hg
  let S := L.comap I.subtype
  have sc : IsClosed (S : Set I) := cl.preimage continuous_subtype_val
  have k : wild I p ≤ S := by
    apply Subgroup.topologicalClosure_minimal _ _ sc
    rw [Subgroup.normalClosure,Subgroup.closure_le]
    intro u hu
    obtain ⟨a,ha,eq⟩ := Group.mem_conjugatesOfSet_iff.mp hu
    obtain ⟨b,rfl⟩ := isConj_iff.mp eq
    apply kill _ (b * a * b⁻¹).property
    have v : Primary p a := ha
    exact (v.map (MulAut.conj b).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const)).map I.subtype continuous_subtype_val
  let f := primeToMap I p
  have inc : Subgroup.zpowers (f x) ≤ S.map f := Subgroup.zpowers_le.mpr ⟨x,m,rfl⟩
  let y : I := ⟨g,hg⟩
  obtain ⟨z,mz,e⟩ := (show f y ∈ S.map f from
    closure_minimal inc (primeToMap_continuous.isClosedMap _ sc) (d (f y)))
  have u : z⁻¹ * y ∈ wild I p := QuotientGroup.eq.mp e
  exact (show y ∈ S by simpa only [mul_inv_cancel_left] using S.mul_mem mz (k u))

end CatLib.Frobenius.External.Companion
