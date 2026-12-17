/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:23:35 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RTwoBalances
public import CatLib.Classification.RankFour.RTwoInductionRows

/-! # The eighteen-root obstruction from a spherical realization of R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

/-- In any putative spherical realization of the quadratic table R₂,
eighteen roots sum to −2−2√10 while their squares have rational part −2. -/
theorem eighteen_twists {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (tab : categoryTable ℂ e=table) (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ ξ : Fin 18→ℂ,(∀ i,IsOfFinOrder (ξ i)) ∧
      ∑ i,ξ i= -2-2*(Real.sqrt 10:ℂ) ∧ ∃ t : ℤ, ∑ i,ξ i^2= -2+(t:ℂ)*(Real.sqrt 10:ℂ) := by
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨L⟩ := induction_data sd e hu tab p hs
  obtain ⟨x,z,prog,bb,bu,uu⟩ := induction_rows L.U L.B L.c L.unit L.dim L.gram
  exact L.roots_of_rows x z prog bb bu uu
end CatLib.RankFour.RTwo
