/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:51:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberAction

/-! # Deck transformations on a lifted common open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace OpenLift

variable {B R G : Type} [CommRing B] [CommRing R] [Group G] {ρ : G →* RingAut R}
    {m : ℕ} {D S : Subring R} [Algebra B D] [Algebra B S] [Algebra B ℂ]
    (L : OpenLift m ρ D S) (c : ∀ b : B, (algebraMap B S b).val = (algebraMap B D b).val)

def inclusion : D →ₐ[B] S :=
  { Subring.inclusion L.le with commutes' := fun b => Subtype.ext (c b).symm }

abbrev restrict : C(Point B S, Point B D) := Point.map (L.inclusion c)

abbrev group := L.stable.action.range

theorem fix (g : L.group) (x : D) : g.val (Subring.inclusion L.le x) = Subring.inclusion L.le x := by
  obtain ⟨_,g,rfl⟩ := g
  have a : x.val ∈ invariants ρ := (show D ≤ invariants ρ by rw [← L.fixed]; exact inf_le_right) x.2
  exact Subtype.ext (a g)

omit [Algebra B ℂ] in
include c in
theorem preserves : Point.Preserves B L.group := by
  intro g b
  rw [show algebraMap B S b = L.inclusion c (algebraMap B D b) from
    ((L.inclusion c).commutes b).symm]
  exact L.fix _ _

theorem orbit (x y : Point B S) :
    L.restrict c x = L.restrict c y ↔ ∃ g : L.group, ∀ a, y.hom (g.val a) = x.hom a := by
  constructor
  · intro e
    apply Point.same L.finite
    intro s m
    have a : s.val ∈ D := L.fixed ▸ (show s.val ∈ S ⊓ invariants ρ from
      ⟨s.2,fun g => congrArg Subtype.val (m (L.stable.action.rangeRestrict g))⟩)
    exact congrArg (fun z => Point.hom z ⟨s.val,a⟩) e
  rintro ⟨g,e⟩
  refine Point.ext fun a => ?_
  exact (e _).symm.trans (congrArg y.hom (L.fix g a))

omit [Algebra B D] in
theorem free_point (hm : 0 < m) (g : L.group) (x : Point B S)
    (fix : ∀ a, x.hom (g.val a) = x.hom a) : g = 1 := by
  obtain ⟨_,g,rfl⟩ := g
  exact Subtype.ext (L.free ℂ (Nat.cast_ne_zero.mpr hm.ne') x.hom.toRingHom g fix)

theorem onto [IsDomain R] : Surjective (L.restrict c) := by
  let _ := (Subring.inclusion L.le).toAlgebra
  have : IsScalarTower B D S := IsScalarTower.of_algebraMap_eq fun b => Subtype.ext (c b)
  have := L.finite
  have := L.stable.galois L.le L.fixed
  let _ := Algebra.IsInvariant.isIntegral D S L.group
  exact Point.onto (B := B) (S := S) (D := D) (Subring.inclusion_injective L.le)

theorem regular [IsDomain R] (hm : 0 < m) (cov : IsCoveringMap (L.restrict c)) :
    let _ := (L.preserves c).action
    IsQuotientCoveringMap (L.restrict c) L.group :=
  (L.preserves c).regular cov.isLocalHomeomorph (L.onto c) (L.orbit c) (L.free_point hm)

end OpenLift

end CatLib.Frobenius.External.Companion.Specialization
