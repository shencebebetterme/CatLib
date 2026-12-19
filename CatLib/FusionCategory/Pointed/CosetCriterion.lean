/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:20:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CosetPresentation
public import CatLib.GroupTheory.Naidu.Conjugation
public import CatLib.FusionCategory.Pointed.MoritaCriterion
public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Naidu’s group-cochain test for categorical Morita equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory Naidu
open scoped Classical
set_option maxHeartbeats 950000
universe u
variable {k G J : Type u} [Field k] [Group G] [Group J] {ω : G → G → G → kˣ}
  {ξ : J → J → J → kˣ} {h : IsAssociatorCocycle ω}
set_option backward.isDefEq.respectTransparency false

open SubgroupDatum

namespace SubgroupDatum

variable {H : Subgroup G} [H.Normal] {u : Naidu.Section (QuotientGroup.mk' H)}
  (m : Input u ω)

/-- The subgroup algebra associated to the restriction of a coset cochain. -/
def fromInput (h : IsAssociatorCocycle ω) : SubgroupDatum h :=
  ⟨H,fun a b => (m.μ 1 a.val b.val)⁻¹,
    m.restriction (fun a => (QuotientGroup.eq_one_iff a.val).mpr a.property)⟩

theorem input_scalar (x : G) : (fromInput m h).ScalarMatch (fromInput m h) x := by
  refine ⟨(Subgroup.normal_iff_map_conj_eq.mp (inferInstance : H.Normal) x).symm,
    fun a => m.correction x a.val,fun a b => ?_⟩
  exact m.conjugation x a.val b.val ((QuotientGroup.eq_one_iff a.val).mpr a.property)

variable [Finite G] [IsAlgClosed k] [CharZero k]

theorem input_admissible (a : IsMulCommutative H) : (fromInput m h).Admissible :=
  (fromInput m h).pointed_dual_iff.mp ((fromInput m h).pointed_dual_iff_scalar.mpr
    ⟨a,(inferInstance : H.Normal),input_scalar m⟩)

private theorem restriction_ratio {V : Type*} [CommGroup V] {a b c x y : V}
    (e : y * x⁻¹ * a * b = c) : x / y = a * b / c := by
  rw [← e,div_eq_div_iff_mul_eq_mul]
  simp [mul_comm,mul_left_comm]

theorem input_recognition (a : IsMulCommutative H) (n : IsNormalizedAssociator ω)
    (z : IsAssociatorCocycle ξ) :
    let s := input_admissible (h := h) m a
    m.Presents ξ ↔ ∃ f : J ≃* s.dualGroup,
      z.cohomologyClass = (s.dualAssociator_cocycle.comap f.toMonoidHom).cohomologyClass := by
  intro s
  let : (fromInput m h).H.Normal := s.normal
  obtain ⟨θ,_,l,w,e⟩ := s.dualAssociator_cocycle.exists_normalized
  let t := s.cosetData n u l e
  obtain ⟨d,hd⟩ := s.coset_restriction n u l e
  let g := Admissible.subgroupEquiv (P := fromInput m h)
  let v := Naidu.Section.ofSurjective s.projection_surjective
  obtain ⟨r,v',p,he⟩ := t.realize u v (s.pairing_bijective n u l e) m (fun i => d (g i))
    (fun i j => restriction_ratio (hd (g i) (g j)))
  conv_lhs => rw [← he,r.recognition u v' p e]
  exact exists_congr fun f => (z.cohomologyClass_eq_iff
    (s.dualAssociator_cocycle.comap f.toMonoidHom)).symm

end SubgroupDatum

variable [Finite G] [Finite J] [IsAlgClosed k] [CharZero k]
  (h : IsAssociatorCocycle ω) (z : IsAssociatorCocycle ξ)

/-- Naidu 5.8. On the right, only groups, cochains, equations (21), (24)
and a change of representative of the third cohomology class occur. -/
theorem morita_iff_coset (n : IsNormalizedAssociator ω) :
    AreCategoricallyMoritaEquivalent.{u+1,u} k (TwistedGradedVec ω h) (TwistedGradedVec ξ z) ↔
      Naidu.Criterion ω ξ := by
  rw [morita_iff_dual_group]
  constructor
  · rintro ⟨P,s,f,hf⟩
    let := s.normal
    let u := Naidu.Section.ofSurjective (QuotientGroup.mk'_surjective P.H)
    let v := Naidu.Section.ofSurjective s.projection_surjective
    obtain ⟨θ,_,l,w,e⟩ := s.dualAssociator_cocycle.exists_normalized
    let t := s.cosetData n u l e
    refine ⟨P.H,s.abelian,s.normal,u,t.input u v,?_⟩
    exact (t.recognition u v (s.pairing_bijective n u l e) e).mpr
      ⟨f,(z.cohomologyClass_eq_iff (s.dualAssociator_cocycle.comap f.toMonoidHom)).mp hf⟩
  rintro ⟨H,a,N,u,m,hm⟩
  exact ⟨fromInput m h,input_admissible m a,(input_recognition (h := h) m a n z).mp hm⟩

end CatLib.TwistedGradedVec
