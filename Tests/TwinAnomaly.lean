/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:07:48 +08:00
-/
import CatLib.Models.GradedVec.Twist.TwinAnomaly

open CatLib CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center

-- A vanishing class produces a new algebra even for a presentation
-- in which the chosen algebra T has no specified subgroup model.
example {Q : Type} [Group Q] [Finite Q] {η : Q → Q → Q → ℂˣ}
    (hη : IsAssociatorCocycle η) (ne : Nat.card Q ≠ 1) (zero : hη.cohomologyClass = 0)
    (T : Mon (Center (TwistedGradedVec η hη))) :
    ∃ B : Mon (Center (TwistedGradedVec η hη)),
      IsLagrangianAlgebra ℂ B.X ∧ ¬ Nonempty (B ≅ T) :=
  TwistedGradedVec.exists_other_lagrangian_of_trivial_twist hη ne zero
    LinearBraidedEquivalence.refl T

section
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (ne : P.F ≠ P.H)
local notation "Q" => P.H ⧸ P.F.subgroupOf P.H
include ne

-- One can start with the original A and an equivalence defined on its local modules.
example {A : Mon (Center (TwistedGradedVec ω h))} [IsCommMonObj A.X]
    (et : IsConnectedEtaleAlgebraObject ℂ A.X) (i : A ≅ P.algebra h n)
    {η : (Q) → (Q) → (Q) → ℂˣ} (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη)))
    (zero : hη.cohomologyClass = 0) :
    ∃ B : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X ∧
      Nonempty (A ⟶ B) ∧ ¬ Nonempty (B ≅ P.cover.algebra h n) :=
  P.exists_other_lagrangian_of_trivial_anomaly_of_iso h n ne et i hη E zero

-- Both witnesses are in the ambient center. The isomorphism condition
-- imposes no compatibility with the two inclusions.
example {η : (Q) → (Q) → (Q) → ℂˣ} (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules (P.algebra h n).X)
      (Center (TwistedGradedVec η hη))) (zero : hη.cohomologyClass = 0) :
    ∃ B C : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X ∧
      IsLagrangianAlgebra ℂ C.X ∧ Nonempty (P.algebra h n ⟶ B) ∧
      Nonempty (P.algebra h n ⟶ C) ∧ ¬ Nonempty (B ≅ C) := by
  obtain ⟨B, lag, ext, diff⟩ :=
    P.exists_other_lagrangian_of_trivial_anomaly h n ne hη E zero
  exact ⟨B, P.cover.algebra h n, lag, (P.cover.lagrangian_iff h n).mpr rfl,
    ext, ⟨P.inclusion h n⟩, diff⟩

-- The anomaly conclusion applies to a cocycle constructed from the local category.
example (unique : ∀ B : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X →
    Nonempty (P.algebra h n ⟶ B) → Nonempty (B ≅ P.cover.algebra h n)) :
    ∃ (η : (Q) → (Q) → (Q) → ℂˣ) (hη : IsAssociatorCocycle η),
      IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧ hη.cohomologyClass ≠ 0 ∧
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules (P.algebra h n).X)
        (Center (TwistedGradedVec η hη))) := by
  obtain ⟨η, hη, norm, unit, ⟨E⟩⟩ := P.exists_local_center_equivalence h n
  exact ⟨η, hη, norm, unit, P.anomaly_of_unique_lagrangian h n ne hη E unique, ⟨E⟩⟩
end

#print axioms LocalModules.iso_of_ambient_iso_of_transitive
#print axioms LocalModules.ambientAlgebra_lagrangian
#print axioms TwistedGradedVec.exists_other_lagrangian_of_untwisted
#print axioms TwistedGradedVec.exists_other_lagrangian_of_trivial_twist
#print axioms TwistedEtaleDatum.exists_other_lagrangian_of_trivial_anomaly_of_iso
#print axioms TwistedEtaleDatum.exists_other_lagrangian_of_trivial_anomaly
#print axioms TwistedEtaleDatum.anomaly_of_unique_lagrangian
