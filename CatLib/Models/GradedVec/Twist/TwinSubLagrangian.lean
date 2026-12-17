/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:22:11 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinExtensions
public import CatLib.Models.GradedVec.Twist.TwinAnomaly
public import CatLib.GroupTheory.CircleAssociator

/-! # The reduced anomaly of a sub-Lagrangian algebra

Corollary II.12 of Gai, Schäfer-Nameki and Warman, *Twin Algebras*,
https://arxiv.org/abs/2605.31602. If there is only one ambient Lagrangian
extension class, the cocycle of the quotient center is nontrivial in
H³(H/F,U(1)). The local category below is formed over the original A.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (A : Mon (Center (TwistedGradedVec ω h)))

/-- For any presentation A ≅ A(H,F,γ,ε), uniqueness of the ambient
Lagrangian target rules out a trivial class for every quotient-center
equivalence, even if the presentation or the equivalence is changed. -/
theorem anomaly_of_unique_extension [IsCommMonObj A.X] (s : IsSubLagrangianAlgebra ℂ A)
    (one : (lagrangianExtensions ℂ A).ncard = 1)
    (P : TwistedEtaleDatum ω) (i : A ≅ P.algebra h n)
    {η : (P.H ⧸ P.F.subgroupOf P.H) → (P.H ⧸ P.F.subgroupOf P.H) →
      (P.H ⧸ P.F.subgroupOf P.H) → ℂˣ}
    (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη))) :
    hη.cohomologyClass ≠ 0 := by
  have ne := mt (P.lagrangian_iff h n).mpr (s.of_iso i).nonlagrangian
  intro zero
  obtain ⟨B,lag,ext,diff⟩ :=
    P.exists_other_lagrangian_of_trivial_anomaly_of_iso h n ne s.etale i hη E zero
  exact diff (iso_of_unique_lagrangianExtension one lag ((P.cover.lagrangian_iff h n).mpr rfl)
    ext ⟨i.hom ≫ P.inclusion h n⟩)

/-- Corollary II.12, second assertion. If a sub-Lagrangian algebra A
has a unique Lagrangian extension up to isomorphism, the reduced category
is Z(Vec_{H/F}^η) with [η] ≠ 0 in H³(H/F,U(1)). -/
theorem subLagrangian_anomaly (s : IsSubLagrangianAlgebra ℂ A)
    (one : (lagrangianExtensions ℂ A).ncard = 1) :
    letI := s.etale.1.1
    ∃ P : TwistedEtaleDatum ω, Nonempty (A ≅ P.algebra h n) ∧
      let Q := P.H ⧸ P.F.subgroupOf P.H
      ∃ (η : Q → Q → Q → ℂˣ) (hη : IsAssociatorCocycle η) (u : IsUnitaryAssociator η),
        IsNormalizedAssociator η ∧ (u.circleCocycle hη).cohomologyClass ≠ 0 ∧
        Nonempty (LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη))) := by
  let := s.etale.1.1
  obtain ⟨P,⟨i⟩⟩ := exists_etaleDatum h n A s.etale
  obtain ⟨η,hη,nη,u,⟨E⟩⟩ := P.local_center_of_iso h n s.etale i
  exact ⟨P,⟨i⟩,η,hη,u,nη,u.circle_class_ne_zero hη
    (anomaly_of_unique_extension h n A s one P i hη E),⟨E⟩⟩

end CatLib.TwistedGradedVec
