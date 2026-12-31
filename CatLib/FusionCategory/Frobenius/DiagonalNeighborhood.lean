/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:25:35 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OpenDiagonalAction

/-! # Extending a diagonal subgroup to the profinite completion
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}

open External.Companion (incl)
variable {R : Representation ℂ (completion G) V}

def diagonalOn (H : Subgroup G) (b : Basis I ℂ V) (τ : Representation ℂ G V) : Prop :=
  ∀ g ∈ H, ∀ i, ∃ a : ℂ, τ g (b i) = a • b i

theorem extends_axis {H : Subgroup G} [H.Normal] [H.FiniteIndex]
    (c : PlaceContinuous κ.toRingHom R) (h : diagonalOn H b (R.comp (External.Companion.incl G))) :
    ∃ U : Set (completion G), IsOpen U ∧ 1 ∈ U ∧
      ∀ g ∈ U, ∀ i, R g (b i) = axis b R i g • b i := by
  let : TopologicalSpace (G ⧸ H) := ⊥
  let : DiscreteTopology (G ⧸ H) := ⟨rfl⟩
  obtain ⟨q,e⟩ := extend_compact (QuotientGroup.mk' H)
  let U := q ⁻¹' ({1} : Set (G ⧸ H))
  have op : IsOpen U := (isOpen_discrete _).preimage q.continuous
  refine ⟨U,op,map_one q,fun g hg i => ?_⟩
  let E := {a | R a (b i) = axis b R i a • b i}
  have cl : IsClosed E := by
    let L := LinearMap.toSpanSingleton ℂ V (b i)
    have p := c.map (LinearMap.applyₗ (b i))
    exact p.closed_equal ((p.map (b.coord i)).map L)
  have t : g ∈ Uᶜ ∪ E := by
    refine (incl_dense G).induction_on (p := fun z => z ∈ Uᶜ ∪ E) g
      (op.isClosed_compl.union cl) ?_
    intro a
    by_cases m : a ∈ H
    · obtain ⟨v,t⟩ := h a m i
      have k : R (External.Companion.incl G a) (b i) = v • b i := t
      right
      change R (External.Companion.incl G a) (b i) = axis b R i _ • b i
      rw [on_axis k,k]
    · left
      intro z
      apply m
      exact (QuotientGroup.eq_one_iff a).mp ((e a).symm.trans z)
  exact t.resolve_left (not_not.mpr hg)

theorem diagonal_neighborhood [Finite I] {H : Subgroup G} [H.Normal] [H.FiniteIndex]
    (c : PlaceContinuous κ.toRingHom R) (h : diagonalOn H b (R.comp (External.Companion.incl G))) :
    ∃ N : OpenNormalSubgroup (completion G),
      Diagonal κ (⟨QuotientGroup.mk' N.toSubgroup,QuotientGroup.continuous_mk⟩ :
        completion G →ₜ* (completion G ⧸ N.toSubgroup)) R b := by
  obtain ⟨U,o,l,a⟩ := extends_axis c h
  let W (i) := {g | Near κ (axis b R i g)}
  have op (i) : IsOpen (W i) := isOpen_lt ((axis_cont c b i).sub continuous_const).norm continuous_const
  have w : (1 : completion G) ∈ ⋂ i, W i := by
    apply mem_iInter.mpr
    intro i
    change Near κ (axis b R i 1)
    have e : axis b R i 1 = 1 := on_axis (by rw [map_one,End.one_apply,one_smul])
    rw [e]
    exact near_one
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.inter (isOpen_iInter_of_finite op)) ⟨l,w⟩
  refine ⟨N,c,fun g hg => a g (sub ((QuotientGroup.eq_one_iff _).mp hg)).1,
    fun g hg i => ?_⟩
  exact mem_iInter.mp (sub ((QuotientGroup.eq_one_iff _).mp hg)).2 i

end CatLib.Frobenius.Growth.Torus
