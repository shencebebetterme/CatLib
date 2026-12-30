/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:00:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusMap
public import CatLib.FusionCategory.Frobenius.ResidueDuality

/-! # Quotienting an arithmetic group by a family of geometric subgroups

For a conjugacy-stable family, passing to the geometric subgroup
commutes with killing inertia. This constructs the two fundamental
groups needed to apply the affine-curve trace formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set

variable {A B V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {ρ : Representation ℂ A V} {S : Set A}
variable [IsTopologicalGroup B] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]

theorem NormalInclusion.geometric_kernel (N : NormalInclusion j)
    (geom : S ⊆ j.range) (stable : ∀ x ∈ S, ∀ a, a*x*a⁻¹ ∈ S) :
    ((Subgroup.normalClosure S).topologicalClosure).comap j ≤
      (Subgroup.normalClosure (j ⁻¹' S)).topologicalClosure := by
  let M := (Subgroup.normalClosure (j ⁻¹' S)).topologicalClosure
  let L := M.map j
  have inc : S ⊆ L := by
    intro x hx
    obtain ⟨y,rfl⟩ := geom hx
    exact ⟨y,Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (show y ∈ j ⁻¹' S from hx)),rfl⟩
  have h : Subgroup.normalClosure S ≤ L :=
    (Subgroup.normalClosure_le_normal (N := L.normalCore)
      (fun x hx a => inc (stable _ hx a))).trans L.normalCore_le
  have c : IsClosed (L : Set A) := ((Subgroup.isClosed_topologicalClosure
    (Subgroup.normalClosure (j ⁻¹' S))).isCompact.image N.continuous).isClosed
  intro g hg
  obtain ⟨x,m,e⟩ := Subgroup.topologicalClosure_minimal _ h c (show j g ∈ _ from hg)
  exact (N.injective e) ▸ m

variable [CompactSpace A] [TotallyDisconnectedSpace A]

/-- Both the map of geometric groups and the universal arithmetic
factorization are available before choosing any coefficients. -/
theorem NormalInclusion.unramified_universal (N : NormalInclusion j)
    (geom : S ⊆ j.range) (stable : ∀ x ∈ S, ∀ a, a*x*a⁻¹ ∈ S) (p : ℕ) :
    ∃ (Q U : ProfiniteGrp.{0}) (k : Q →* U) (s : B →* Q) (t : A →* U),
      FrobeniusMap j k s t ∧ TameKernel p s (j ⁻¹' S) ∧ (∀ x ∈ S, t x = 1) ∧
      Function.Surjective t ∧
      ∀ {M : Type} [Monoid M] (f : A →* M), IsClosed (f.ker : Set A) →
        (∀ x ∈ S, f x = 1) → ∃ u : U →* M, f = u.comp t := by
  let R := (Subgroup.normalClosure S).topologicalClosure
  have : R.Normal := Subgroup.is_normal_topologicalClosure _
  have cl : IsClosed (R : Set A) := Subgroup.isClosed_topologicalClosure _
  have := quotient_disconnected R cl
  let t := QuotientGroup.mk' R
  have ct : Continuous t := QuotientGroup.continuous_mk
  have kt (x) (h : x ∈ S) : t x = 1 :=
    (QuotientGroup.eq_one_iff x).mpr (Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure h))
  let k := (t.comp j).range.subtype
  let s := (t.comp j).rangeRestrict
  have cs : Continuous s := (ct.comp N.continuous).subtype_mk _
  have : CompactSpace (t.comp j).range := Function.Surjective.compactSpace cs
    (MonoidHom.rangeRestrict_surjective _)
  have kn : k.range.Normal := by
    rw [Subgroup.range_subtype,MonoidHom.range_comp]
    exact N.normal.map _ (QuotientGroup.mk'_surjective _)
  have E : FrobeniusMap j k s t :=
    ⟨N,⟨continuous_subtype_val,Subtype.val_injective,kn⟩,cs,ct,
      MonoidHom.rangeRestrict_surjective _,fun _ => rfl⟩
  refine ⟨ProfiniteGrp.of (t.comp j).range,ProfiniteGrp.of (A ⧸ R),k,s,t,E,?_,kt,
    QuotientGroup.mk'_surjective _,?_⟩
  swap
  · intro M _ f closed kill
    have le : R ≤ f.ker := Subgroup.topologicalClosure_minimal _
      (Subgroup.normalClosure_le_normal (fun x m => kill x m)) closed
    exact ⟨QuotientGroup.lift R f le,rfl⟩
  apply TameKernel.of_generators
  · intro g h
    exact Subtype.ext (kt (j g) h)
  intro g m
  have h : t (j g) = 1 := congrArg Subtype.val (show s g = 1 from m)
  exact N.geometric_kernel geom stable ((QuotientGroup.eq_one_iff (j g)).mp h)

theorem NormalInclusion.unramified_quotient (N : NormalInclusion j)
    (geom : S ⊆ j.range) (stable : ∀ x ∈ S, ∀ a, a*x*a⁻¹ ∈ S)
    (c : PlaceContinuous κ ρ) (unr : ∀ x ∈ S, ρ x = 1) (p : ℕ) :
    ∃ (Q U : ProfiniteGrp.{0}) (k : Q →* U) (s : B →* Q) (t : A →* U)
      (τ : Representation ℂ U V),
      FrobeniusMap j k s t ∧ TameKernel p s (j ⁻¹' S) ∧ (∀ x ∈ S, t x = 1) ∧
      PlaceContinuous κ τ ∧ ρ = pull τ t := by
  obtain ⟨Q,U,k,s,t,F,T,kt,onto,h⟩ := N.unramified_universal geom stable p
  obtain ⟨τ,e⟩ := h ρ (c.closed_equal (.const 1)) unr
  refine ⟨Q,U,k,s,t,τ,F,T,kt,fun f => ?_,e⟩
  apply (F.arith.isClosedMap.isQuotientMap F.arith onto).continuous_iff.mpr
  rw [e] at c
  exact c f

end CatLib.Frobenius.External.Companion
