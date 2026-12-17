/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:14:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.ActionObstruction

/-! # The torsor of lifts over invertible objects

For fixed braided functors `T_g` representing an outer action on a
nondegenerate braided fusion category `B`, associative comparison systems
up to monoidal intertwiners form a torsor for `H²(G, Inv(B))` when inhabited.
The action of a two-cocycle `j` changes the multiplication comparisons by
the monodromy automorphisms of the invertible objects `j(g,h)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass.Representatives
open CategoryTheory MonoidalCategory TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type (max u v)} [Category.{v} B] [BraidedFusionCategory k B]
  {G : Type (max u v)} [Group G] {ρ : G →* BraidedAutEquivClass k B}
  (nd : IsMugerNondegenerate B) {R : Representatives ρ}

namespace Coherent
variable (m : R.Coherent)

/-- Choosing the base comparison system `m` identifies the isomorphism
classes of coherent systems with `H²(G, Inv(B))`. -/
def invertibleClassification : Quotient (isomorphism R) ≃
    groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2 :=
  m.classification.trans (invertibleCohomology ρ nd 2).toEquiv

/-- The coordinate of `n` is the class of the comparison ratio `n/m`,
interpreted as a two-cocycle of invertible objects by inverse monodromy. -/
theorem invertibleClassification_mk (n : R.Coherent) :
    m.invertibleClassification nd (Quotient.mk (isomorphism R) n) =
      (CoefficientTransport.two _ (inverseMonodromy_equivariant ρ nd)
        (m.property.ratio_cocycle n.property)).cohomologyClass :=
  CoefficientTransport.cohomology_two _ (inverseMonodromy_equivariant ρ nd)
    (m.property.ratio_cocycle n.property)

/-- Postcompose each comparison `T_g T_h ≅ T_{gh}` by the monodromy
automorphism of `j(g,h)`. -/
def invertibleTwist {j : G → G → (Skeleton B)ˣ}
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) : R.Coherent :=
  m.twist (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj)

/-- Changing comparisons by monodromy of `j` gives precisely the class `[j]`. -/
theorem invertibleClassification_twist {j : G → G → (Skeleton B)ˣ}
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    m.invertibleClassification nd (Quotient.mk (isomorphism R) (m.invertibleTwist nd hj)) =
      hj.cohomologyClass := by
  change invertibleCohomology ρ nd 2 (m.coordinate
    (m.twist (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj))) = _
  rw [coordinate_twist, invertibleCohomology, CoefficientTransport.cohomology_two]
  apply (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨fun _ => 1, fun a b => by simp⟩

/-- The additive torsor structure on comparison systems modulo monoidal
intertwiners, using the genuine action on `Inv(B)`. -/
@[instance_reducible] def invertibleTorsor :
    AddTorsor (groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2)
      (Quotient (isomorphism R)) :=
  CoefficientTransport.torsor (invertibleCohomology ρ nd 2) m.torsor

/-- The difference of two classes is the invertible-object coordinate of
their ratio, independently of the base system. -/
theorem invertible_vsub_mk (p n : R.Coherent) :
    letI := m.invertibleTorsor nd
    Quotient.mk (isomorphism R) p -ᵥ Quotient.mk (isomorphism R) n =
      n.invertibleClassification nd (Quotient.mk (isomorphism R) p) := by
  let := m.torsor
  exact congrArg (invertibleCohomology ρ nd 2) (m.vsub_mk p n)

/-- Torsor translation by the class of `j` is realized by the actual
monodromy twist of the comparison isomorphisms. -/
theorem invertible_vadd_mk (n : R.Coherent) {j : G → G → (Skeleton B)ˣ}
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    letI := m.invertibleTorsor nd
    hj.cohomologyClass +ᵥ Quotient.mk (isomorphism R) n =
      Quotient.mk (isomorphism R) (n.invertibleTwist nd hj) := by
  let := m.torsor
  let e := invertibleCohomology ρ nd 2
  have eq : e.symm hj.cohomologyClass = n.coordinate (n.invertibleTwist nd hj) :=
    e.symm_apply_eq.mpr (n.invertibleClassification_twist nd hj).symm
  change e.symm hj.cohomologyClass +ᵥ Quotient.mk (isomorphism R) n = _
  rw [eq, invertibleTwist, coordinate_twist]
  exact m.vadd_mk n _

end Coherent

/-- When `O₃(ρ)` vanishes, the lift classes on any chosen representatives
are noncanonically parametrized by `H²(G, Inv(B))`. -/
theorem invertibleClassification_of_vanishing (R : Representatives ρ)
    (h : invertibleObstruction₃ ρ nd = 0) :
    Nonempty (Quotient (Coherent.isomorphism R) ≃
      groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) := by
  obtain ⟨m⟩ := R.nonempty_coherent_iff.mpr ((invertibleObstruction₃_eq_zero_iff ρ nd).mp h)
  exact ⟨m.invertibleClassification nd⟩

end CatLib.BraidedAutEquivClass.Representatives
