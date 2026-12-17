/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:19:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DoubleCosetStabilizer
public import CatLib.RepresentationTheory.Projective.FiberClassification

/-! # Simple bimodules on a double coset

Gelaki–Naidu, Theorem 5.1. We use right projective actions of the
opposite stabilizer, equivalently left actions of the stabilizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open DoubleCosetSupport TwistedGradedVec MonoidalLeftAction
open scoped MonoidalLeftAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => RightModules.regular (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "W" => LeftActionModules (RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω)))
  (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

variable [IsAlgClosed k] [CharZero k]
local instance preservesSubgroupAction' :
    PreservesFiniteColimits (actionLeft M (Alg).X) := (actionLeft_exact (Alg).X).2
local notation "V" => @freeAt k G _ _ _ ω hω H ψ hψ
local notation "I" => @inducedAt k G _ _ _ ω hω H ψ hψ
local notation "E" => Bimodule.actionModuleEquivalence (Alg) (Alg)

/-- The induced bimodule represents evaluation at x. -/
def evaluationEquiv (x : G) (i : SimpleClass D) :
    (I x ⟶ ((SimpleClass.equivOfEquivalence (E)) i).rep) ≃ₗ[k] i.rep.X.obj.obj ⟨x⟩ :=
  (Linear.homCongr k (Iso.refl (I x)) (SimpleClass.mapRepIso (E).functor i)).trans
    ((LinearAdjunction.homEquiv k (leftActionMonad M (Alg).X).adj (V x)
      ((E).functor.obj i.rep)).symm.trans
      ((LinearAdjunction.homEquiv k (rightModuleMonad (Alg).X).adj (L x)
        (Bimodule.right i.rep)).symm.trans (GradedVec.fromLineLinearEquiv i.rep.X x)))

/-- Fix x in G. The nonzero x-fibres of simple bimodules are precisely the
irreducible projective representations for a normalized stabilizer multiplier,
each occurring at a unique simple label. -/
theorem simple_classification (x : G) :
    ∃ (β : (stabilizerAt H x)ᵐᵒᵖ → (stabilizerAt H x)ᵐᵒᵖ → kˣ)
      (r : ∀ i : SimpleClass D, ProjectiveRightAction β (i.rep.X.obj.obj ⟨x⟩)),
      (∀ a b c, β a b * β (a*b) c = β b c * β a (b*c)) ∧
      (∀ a, β 1 a = 1 ∧ β a 1 = 1) ∧
      (∀ i, (r i).Irreducible ↔ degree i = q x) ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] (s : ProjectiveRightAction β Y),
        s.Irreducible → ∃! i, Nonempty ((r i).IntertwiningEquiv s) := by
  obtain ⟨β,⟨b⟩⟩ := exists_projective_basis (hω := hω) (hψ := hψ) x
  let := RightModules.finiteAbelian_of_separable k (Alg).X (separable hω H ψ hψ)
  let ss := LeftActionModules.semisimple M (Alg).X k (separable hω H ψ hψ)
    (semisimple_indecomposable hω H ψ hψ).1
  obtain ⟨r,irr,uniq⟩ := b.classify_fibers (SimpleClass.equivOfEquivalence (E))
    (fun i : SimpleClass D => ↥(i.rep.X.obj.obj ⟨x⟩)) (evaluationEquiv x) (ss _)
    (fun X _ => projective_of_semisimple ss X)
  exact ⟨β,r,b.cocycle,b.normalized,fun i => (irr i).trans (degree_iff i x).symm,uniq⟩

end CatLib.GroupTheoreticalCategory
