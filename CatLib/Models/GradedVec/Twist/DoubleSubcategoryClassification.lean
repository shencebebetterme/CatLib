/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:48:13 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.Models.GradedVec.Twist.DoubleFusion
public import CatLib.Models.GradedVec.Twist.DoubleTripleRecovery

/-! # Fusion subcategories of the twisted quantum double

Naidu, Nikshych and Witherspoon, *Fusion subcategories of representation
categories of twisted quantum doubles of finite groups*, Theorem 5.11.
We use right representations, with the multiplier of r_y r_x equal to θ_a(x,y).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec
attribute [local instance] centerRigid fusionCategory_center braidedFusionCenter
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Fusion subcategories of Repᵣ(D^ω(G)) correspond bijectively to triples
(K,H,B) of commuting normal subgroups and an invariant ω-bicharacter. -/
def subcategoryClassification : DoubleTriple ω ≃ ClosedSimpleClasses k (Rep h n) := by
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  exact (DoubleTriple.centerSubcategoryClassification h n).trans
    (ClosedSimpleClasses.comapEquivalence k e).toEquiv

/-- Membership in S(K,H,B) can be tested directly on every nonzero flux
M p_a of M. One needs a ∈ K and r_b = B(a,b) id there for each b ∈ H. -/
theorem subcategoryClassification_iff (P : DoubleTriple ω) (M : Rep h n) :
    (subcategoryClassification h n P).property M ↔
      P.objects h ((braidedCenterEquivalence h n).inverse.obj M) := by
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  rw [← P.subcategory_property h n]
  exact ClosedSimpleClasses.comapEquivalence_property k e (P.subcategory h) M

end CatLib.TwistedDouble
