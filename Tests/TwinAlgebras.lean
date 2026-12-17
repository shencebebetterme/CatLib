/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:25:04 +08:00
-/
import CatLib.Models.GradedVec.Twist.TwinSubLagrangian
import CatLib.Models.GradedVec.Twist.TwinMaximality

/-! Standalone clients for the embedding criterion and both assertions of II.12. -/

open CatLib CategoryTheory CatLib.FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P D : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

-- A map constructed from a marked block really embeds the underlying central object.
example {x : G} {c : G → ℂˣ} (e : P.BlockEmbedding D x 1 c) :
    Mono (e.hom h n).hom := by
  let := (P.connectedEtale h n).splitMono (e.hom h n).hom (D.connectedEtale h n).not_isZero
  infer_instance

-- Recover the point and all active coefficients of an arbitrary map.
example (m : P.algebra h n ⟶ D.algebra h n) :
    ∃ (x : G) (c : G → ℂˣ), P.BlockEmbedding D x 1 c ∧
      ∀ a (v : P.transferFiber a), (TwistedEtaleDatum.fiberMap m a v).val 1 = (c a : ℂ) * v.val x := by
  obtain ⟨x,c,e,rfl⟩ := TwistedEtaleDatum.exists_blockHom m
  exact ⟨x,c,e,fun _ v => e.sectionMap_at_one h n v⟩

-- Antisymmetry gives an algebra isomorphism even if the two given maps are unrelated.
example (m : P.algebra h n ⟶ D.algebra h n) (f : D.algebra h n ⟶ P.algebra h n) :
    Nonempty (P.algebra h n ≅ D.algebra h n) := by
  have eq : P.algebraClass h n = D.algebraClass h n :=
    le_antisymm ((P.le_iff_blockEmbedding D h n).mpr ((P.hom_iff_blockEmbedding D h n).mp ⟨m⟩))
      ((D.le_iff_blockEmbedding P h n).mpr ((D.hom_iff_blockEmbedding P h n).mp ⟨f⟩))
  exact (CondensableAlgebraClass.of_eq_of_iff (P.connectedEtale h n) (D.connectedEtale h n)).mp eq

-- A subgroup cover and a compatible trivialization give exactly two classes.
example (cov : P.F ⋖ P.H) (ψ : P.H → P.H → ℂˣ) (law : IsSubgroupAlgebraCochain ω P.H ψ)
    (ext : P.CompatibleExtension ψ) : (lagrangianExtensions ℂ (P.algebra h n)).ncard = 2 := by
  have s := (P.subLagrangian_iff_covBy h n).mpr cov
  exact (s.count P h n).2.mpr ⟨ψ,law,ext⟩

-- The quotient anomaly can be tested against an independently supplied equivalence.
example (s : P.IsSubLagrangian h n) (one : (lagrangianExtensions ℂ (P.algebra h n)).ncard = 1)
    {η : (P.H ⧸ P.F.subgroupOf P.H) → (P.H ⧸ P.F.subgroupOf P.H) →
      (P.H ⧸ P.F.subgroupOf P.H) → ℂˣ}
    (hη : IsAssociatorCocycle η) (u : IsUnitaryAssociator η)
    (E : LinearBraidedEquivalence ℂ (LocalModules (P.algebra h n).X)
      (Center (TwistedGradedVec η hη))) : (u.circleCocycle hη).cohomologyClass ≠ 0 :=
  u.circle_class_ne_zero hη (TwistedGradedVec.anomaly_of_unique_extension h n _ s one P
    (Iso.refl _) hη E)

#print axioms TwistedEtaleDatum.exists_blockHom
#print axioms TwistedEtaleDatum.iso_iff_conjugate
#print axioms TwistedEtaleDatum.lagrangian_iso_iff_conjugate
#print axioms TwistedEtaleDatum.le_iff_blockEmbedding
#print axioms TwistedEtaleDatum.lt_of_restriction
#print axioms TwistedEtaleDatum.coverExtension
#print axioms TwistedEtaleDatum.subLagrangian_iff_covBy
#print axioms TwistedEtaleDatum.IsSubLagrangian.count
#print axioms TwistedGradedVec.subLagrangian_one_or_two
#print axioms TwistedGradedVec.anomaly_of_unique_extension
#print axioms TwistedGradedVec.subLagrangian_anomaly
