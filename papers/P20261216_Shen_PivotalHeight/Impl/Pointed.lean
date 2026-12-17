/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:01:08 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicCharacter
public import CatLib.FusionCategory.ModularHeight.CyclicEquivalence

/-! # The cyclic pointed input for the family of rank `24N`, §10 -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits FusionCenter ModularHeight CyclicMetric
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 2200000
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The third factor in Theorem 10.6. The four branches are pairwise
orthogonal, and the lifts of the involution all have square of order `2 ^ n`. -/
theorem pointed_third (n : ℕ) :
    ∃ (M : Witt.Model ℂ) (r : RibbonStructure M.C) (R : M.C) (_ : MonObj R)
      (h : IsConnectedEtaleAlgebraObject ℂ R),
      letI : BraidedFusionCategory ℂ (LocalModules R) := LocalModules.braidedFusion ℂ R h
      IsPointedTensorCategory (C := M.C) ∧ PositiveRibbon r ∧ r.θ.hom.app R = 𝟙 R ∧
      Module.finrank ℂ (R ⟶ R) = (2 ^ n) ∧
      ∃ (e : Fin 4 ≃ SimpleClass (LocalModules R)) (w : (Skeleton (LocalModules R))ˣ),
        Nonempty ((e 0).rep.obj.A ≅ R) ∧
        (∀ i j, Module.finrank ℂ ((e i).rep.obj.A ⟶ (e j).rep.obj.A) = if i = j then (2 ^ n) else 0) ∧
        w.val = toSkeleton (e 2).rep ∧ orderOf w = 2 ∧
        ∃ _ : {g : (Skeleton M.C)ˣ //
            Occurs g ((fromSkeleton (LocalModules R)).obj w.val).obj.A} ≃ Fin (2 ^ n),
          ∀ g : {g : (Skeleton M.C)ˣ //
            Occurs g ((fromSkeleton (LocalModules R)).obj w.val).obj.A}, orderOf (g.val ^ 2) = (2 ^ n) := by
  let N : ℕ := 2 ^ n
  let : NeZero N := by dsimp [N]; infer_instance
  let := braidedFusion N
  let := commutative N
  let := localFusion N
  refine ⟨model N, ribbon N, (regular N).X, (regular N).mon, connected N, ?_⟩
  exact ⟨pointed N, positive N, (positive N).twist_eq_id (connected N), CyclicMetric.norm N,
    numbering N, generator N ^ 2, ⟨zeroIso N⟩, matrix N, class_eq N 2, secondOrder N,
    counting N, squareOrder N (r := n) rfl⟩

end CatLib.PivotalHeight
