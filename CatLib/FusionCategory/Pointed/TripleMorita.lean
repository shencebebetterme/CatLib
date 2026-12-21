/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:17:13 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TriplePairing
public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Grading.GaloisGrading

/-! # Multiplicities at the unit in the Morita center of a pointed dual -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k] [Fintype G] [IsAlgClosed k] [CharZero k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    (X : Center (TwistedGradedVec ω h))
local notation "R" => Bimod.regular P.alg
local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "E" => GroupTheoreticalCategory.centerEquivalence h P.H P.ψ P.law
set_option synthInstance.maxSize 4096

open GradedVec.SubgroupAlgebra

include n in
theorem morita_unit_iff :
    Module.finrank k (((E).equiv.inverse.obj X).1 ⟶ 𝟙_ D) = Module.finrank k (X ⟶ I) ↔
      ∀ f : Maps X (R), (∀ x, act X (R) x f = f) → UnitLike P X f := by
  let A := P.alg
  let : Simple (RightModules.regular A.X) := P.regular_simple
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  let sep := GroupTheoreticalCategory.separable h P.H P.ψ P.law
  let irr := (semisimple_indecomposable h P.H P.ψ P.law).2
  let := bimoduleFusion k A sep irr
  let := bimoduleForgetAdditive k A sep irr
  let := bimoduleForgetLinear k A sep irr
  let u := translationIso k A sep irr X
  let (a : G) : Module.Finite k (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
  let (a : G) : Module.Finite k ((R).X.obj.obj ⟨a⟩) := (R).X.property.2 a
  let V := LinearMap.range (components X (R))
  let U := LinearMap.range (unitComponents P X)
  have le : U ≤ V := fun f hf => (mem_range_iff X (R) f).mpr
    (UnitLike.fixed n P X ((unit_range n P X f).mp hf))
  have e : Module.finrank k (((E).equiv.inverse.obj X).1 ⟶ 𝟙_ D) = Module.finrank k V :=
    (Linear.homCongr k u (Iso.refl (R))).finrank_eq.trans
      (LinearEquiv.ofInjective _ (components_injective X (R))).finrank_eq
  have t : Module.finrank k (X ⟶ I) = Module.finrank k U :=
    (LinearEquiv.ofInjective _ (unitComponents_injective P X)).finrank_eq
  rw [e,t]
  constructor
  · intro d f hf
    apply (unit_range n P X f).mp
    exact (Submodule.eq_of_le_of_finrank_eq le d.symm).ge ((mem_range_iff X (R) f).mpr hf)
  · intro u
    have eq : V = U := le_antisymm (fun f hf =>
      (unit_range n P X f).mpr (u f ((mem_range_iff X (R) f).mp hf))) le
    rw [eq]

end CatLib.GroupIndicator.SubgroupMaps
