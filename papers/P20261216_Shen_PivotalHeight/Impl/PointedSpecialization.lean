/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:46:15 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedGeneral
public import papers.P20261216_Shen_PivotalHeight.Impl.PointedGluing

/-! # Proposition 10.5 with the original two symplectic factors -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight FusionCenter Witt.Product
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600

variable {M : Witt.Model ℂ} (R : M.C) [MonObj R]
    (hR : IsConnectedEtaleAlgebraObject ℂ R) {s : RibbonStructure M.C}

/-- Proposition 10.5 for every specified matching of local categories. -/
theorem pointed_bounds_of_duality
    (D : LocalDualEquivalence symplectic_rows.T.H.X symplectic_rows.T.hH R hR)
    (hs : PositiveRibbon s) :
    ∃ u : Fin 4 ≃ SimpleClass (LocalModules R),
      (∀ i, s.θ.hom.app (branch u i) = (fourTwist i)⁻¹ • 𝟙 (branch u i)) ∧
      (symplectic_rows.glued R hR D s u).PointedResult :=
  symplectic_rows.of_duality R hR D hs

/-- The positive third factor with its cyclic local category suffices
to produce a gluing satisfying the bounds. -/
theorem pointed_bounds (hs : PositiveRibbon s) :
    letI := LocalModules.braidedFusion ℂ R hR
    LinearBraidedEquivalence ℂ (LocalModules R) (CyclicMetric.Ambient 1) →
    ∃ (u : Fin 4 ≃ SimpleClass (LocalModules R)) (B : Blocks u), B.PointedResult := by
  let := LocalModules.braidedFusion ℂ R hR
  intro E
  obtain ⟨D,u,_,result⟩ := symplectic_rows.of_presentation R hR hs E
  exact ⟨u,symplectic_rows.glued R hR D s u,result⟩

end CatLib.PivotalHeight
