/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:23:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuotientVanishing
public import CatLib.FusionCategory.Frobenius.UnramifiedQuotient

/-! # Weight tests in the faithful quotient of an arithmetic representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


variable {A B V L : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {i : B →* A} {ρ : Representation ℂ A V}


variable [CompactSpace A] [TotallyDisconnectedSpace A]

/-- Cut out the kernel of the given system, so any bounded inertia
exponent applies uniformly to all the subquotients used in induction. -/
theorem faithful (N : NormalInclusion i) (c : PlaceContinuous κ ρ) :
    ∃ (D E : ProfiniteGrp.{0}) (j : D →* E) (s : B →* D) (t : A →* E)
        (σ : Representation ℂ E V),
      FrobeniusMap i j s t ∧ Function.Surjective t ∧ PlaceContinuous κ σ ∧
      ρ = pull σ t ∧ ∀ x, t x = 1 ↔ ρ x = 1 := by
  let R := ρ.ker
  have cl : IsClosed (R : Set A) := c.closed_equal (.const 1)
  have := quotient_disconnected R cl
  let t := QuotientGroup.mk' R
  have ct : Continuous t := QuotientGroup.continuous_mk
  have surj : Function.Surjective t := QuotientGroup.mk'_surjective _
  let j := (t.comp i).range.subtype
  let s := (t.comp i).rangeRestrict
  have cs : Continuous s := (ct.comp N.continuous).subtype_mk _
  have : CompactSpace (t.comp i).range := Function.Surjective.compactSpace cs
    (MonoidHom.rangeRestrict_surjective _)
  have kn : j.range.Normal := by
    rw [Subgroup.range_subtype,MonoidHom.range_comp]
    exact N.normal.map _ surj
  let σ : Representation ℂ (A ⧸ R) V := QuotientGroup.lift R ρ le_rfl
  have F : FrobeniusMap i j s t :=
    ⟨N,⟨continuous_subtype_val,Subtype.val_injective,kn⟩,cs,ct,
      MonoidHom.rangeRestrict_surjective _,fun _ => rfl⟩
  refine ⟨ProfiniteGrp.of (t.comp i).range,ProfiniteGrp.of (A ⧸ R),j,s,t,σ,F,surj,
    fun f => ?_,rfl,fun x => QuotientGroup.eq_one_iff x⟩
  exact (ct.isClosedMap.isQuotientMap ct surj).continuous_iff.mpr (c f)

variable {D E : Type} [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
  {s : B →* D} {t : A →* E} {j : D →* E} {a : A} {σ : Representation ℂ E V}
  (F : FrobeniusMap i j s t)

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
  [CompactSpace B] in
include F in
theorem geom_range : (t.comp i).range = j.range := by
  have e : t.comp i = j.comp s := MonoidHom.ext F.commute
  rw [e]
  exact SetLike.coe_injective (F.surj.range_comp j)

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
  [CompactSpace B] in
include F in
theorem cyclic_image (h : Cyclic i (pull σ t) a) : Cyclic j σ (t a) := by
  obtain ⟨v,e,m⟩ := h
  refine ⟨v,e,fun P p => m P ?_⟩
  intro g
  change σ (t (i g)) v ∈ P
  rw [F.commute]
  exact p _

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
  [CompactSpace B] in
include F in
theorem geometric_image [FiniteDimensional ℂ V] (h : (pull σ j).IsSemisimpleRepresentation) :
    (pull (pull σ t) i).IsSemisimpleRepresentation := by
  have e : Set.range (pull (pull σ t) i) = Set.range (pull σ j) := by
    rw [F.agrees]
    exact F.surj.range_comp (pull σ j)
  rw [semisimple_iff_trace_separates,e,← semisimple_iff_trace_separates]
  exact h

end CatLib.Frobenius.External.Companion.Weights
