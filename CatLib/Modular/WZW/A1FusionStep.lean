/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:02:43 +08:00
-/
module

public import CatLib.Modular.WZW.A1Step
public import CatLib.Modular.WZW.A1Strings
public import CatLib.Modular.WZW.ProjectedSplitting

/-! # A₁ fusion with the first fundamental object

The two highest vectors give an actual direct sum in the graded
category. The quotient removes the second term at the level wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
local notation "A₁" => DynkinType.A 1 le_rfl
section
attribute [local instance] DynkinType.projectedTensorCategory Abelian.hasFiniteBiproducts
variable {k : ℕ} [BraidedCategory ((A₁).WeightModules k)]

local instance : HasBinaryBiproducts ((A₁).AmbientQuotient k) :=
  hasBinaryBiproducts_of_finite_biproducts _

local instance (X Y : (A₁).AmbientQuotient k) : HasBinaryBiproduct X Y :=
  HasBinaryBiproducts.has_binary_biproduct _ _

private def changeBasis (a : Weight A₁ k) :
    a.projectedSimple_A1 ≅ ((A₁).ambientProjection k).obj a.highestRibbon_A1 :=
  ((A₁).ambientProjection k).mapIso a.simpleRibbonIso_A1

theorem interior (hk : 0 < k) (n : ℕ) (hn : n+2 ≤ k) :
    Nonempty ((label k 1 hk).projectedSimple_A1 ⊗
      (label k (n+1) (by omega)).projectedSimple_A1 ≅
      (label k n (by omega)).projectedSimple_A1 ⊞ (label k (n+2) hn).projectedSimple_A1) := by
  obtain ⟨e⟩ := split hk n (by omega)
  let a := label k 1 hk
  let b := label k (n+1) (by omega)
  let c := label k n (by omega)
  let d := label k (n+2) hn
  let l := DynkinType.projectedSplit a.highestRibbon_A1 b.highestRibbon_A1
    c.highestRibbon_A1 d.highestRibbon_A1 e
  exact ⟨(changeBasis a ⊗ᵢ changeBasis b) ≪≫ l ≪≫
    (biprod.mapIso (changeBasis c) (changeBasis d)).symm⟩

theorem wall (hk : 0 < k) :
    Nonempty ((label k 1 hk).projectedSimple_A1 ⊗ (label k k le_rfl).projectedSimple_A1 ≅
      (label k (k-1) (by omega)).projectedSimple_A1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨e⟩ := split hk n le_rfl
  let a := label (n+1) 1 hk
  let b := label (n+1) (n+1) le_rfl
  let c := label (n+1) n (by omega)
  let l := DynkinType.projectedDrop a.highestRibbon_A1 b.highestRibbon_A1
    c.highestRibbon_A1 (string hk (n+2) le_rfl) e (wall_dimension hk)
  exact ⟨(changeBasis a ⊗ᵢ changeBasis b) ≪≫ l ≪≫ (changeBasis c).symm⟩
end

/-- The path-graph tensor rule for the quantum-group trace quotient at every level. -/
theorem rule (k : ℕ) : Rule k := by
  let := DynkinType.braidingA1 k
  exact ⟨fun hk n hn => interior hk n hn, fun hk => wall hk⟩

end CatLib.WZW.A1Step
