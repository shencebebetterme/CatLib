/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:44:36 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.DirectGluing
public import papers.P20261216_Shen_PivotalHeight.Impl.Labels
public import CatLib.Models.WZW.SpecialLinearFour.IsingBranches
public import CatLib.FusionCategory.ModularHeight.ZeroDimension

/-! # Theorem 10.4. The least rank in direct Ising gluing at height one -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open WZW.SpecialLinearFour FusionCenter
set_option maxHeartbeats 240000
set_option maxRecDepth 3400

private theorem example_of_table {M : Witt.Model ℂ} {r : RibbonStructure M.C}
    (hr : PositiveRibbon r)
    (lab : Label ≃ SimpleClass M.C)
    (c : Fin 4 → (Skeleton M.C)ˣ) (bij : Function.Bijective c)
    (mul : ∀ i j, c (i+j) = c i * c j)
    (deg : ∀ i, (c i).val = toSkeleton (lab (corner i)).rep)
    (table : ∃ (A : M.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject ℂ A)
      (n : IsingNumbering (M.condense A h)
        (localPositiveRibbon (X := M) hr A h) ((Ising.ζ ^ 15)⁻¹)),
      ∀ i a, Module.finrank ℂ ((lab a).rep ⟶ (n.e i).rep.obj.A) =
        (WZW.SpecialLinearFour.table i).count (code a)) :
    DirectRank 24 ∧ ∃ C : Model, C.rank = 24 ∧ C.height = 1 ∧
      Nat.card (PivotalStructure C.C) = 2 ∧
      (∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
      ¬ AdmitsSphericalStructure C.C := by
  obtain ⟨A,m,hA,n,coeffs⟩ := table
  have convert_table : ∀ i, WZW.SpecialLinearFour.table i = (AdjointRows.table i).map
      (fun t => 100*t.1.val + 10*t.2.1.val + t.2.2.val) := by decide +kernel
  have rows (i : Fin 4) : row ℂ (c i) = lab (corner i) := by
    have eq := (row_degree (c i)).trans (deg i)
    simpa using SimpleClass.of_eq_iff.mpr (toSkeleton_eq_toSkeleton_iff.mp eq)
  let V : AdjointRows.Embedding (M := M) (R := A) n.e :=
    AdjointRows.fromWZW (M := M) (R := A) (e := n.e) lab c bij mul rows
      (fun i a => (coeffs i a).trans (congrArg (List.count (code a)) (convert_table i)))
  obtain ⟨B,⟨G⟩⟩ := direct_gluing (M := M) hA hr n
  have info := G.of_adjoint V
  exact ⟨⟨M,A,m,n.e,B,⟨G⟩,info.2.1,info.1⟩,B.boundary,info⟩

-- Abstract the WZW model so that the reversal only changes the braiding.
private def onReverse (m : WZW.Model typeA 4) : Witt.Model ℂ :=
  (Witt.ofCategory ℂ m.C m.nondegenerate).reverse

private theorem from_category (m : WZW.Model typeA 4)
    (lab : Label ≃ SimpleClass m.C)
    (c : Fin 4 → (Skeleton m.C)ˣ) (bij : Function.Bijective c)
    (mul : ∀ i j, c (i+j) = c i * c j)
    (deg : ∀ i, (c i).val = toSkeleton (lab (corner i)).rep)
    {r : RibbonStructure (onReverse m).C} (hr : PositiveRibbon r)
    (table : ∃ (A : (onReverse m).C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject ℂ A)
      (n : IsingNumbering ((onReverse m).condense A h)
        (localPositiveRibbon (X := (onReverse m)) hr A h) ((Ising.ζ ^ 15)⁻¹)),
      ∀ i a, Module.finrank ℂ ((lab a).rep ⟶ (n.e i).rep.obj.A) =
        (WZW.SpecialLinearFour.table i).count (code a)) :
    DirectRank 24 ∧ ∃ C : Model, C.rank = 24 ∧ C.height = 1 ∧
      Nat.card (PivotalStructure C.C) = 2 ∧
      (∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
      ¬ AdmitsSphericalStructure C.C :=
  example_of_table (M := onReverse m) hr lab c bij mul deg table

/-- Both WZW inputs, the adjoint algebra and the gluing are constructed
here. The witness is simultaneously a direct gluing and a fusion category
with two pivots of slope order two. -/
theorem direct_example :
    DirectRank 24 ∧ ∃ C : Model, C.rank = 24 ∧ C.height = 1 ∧
      Nat.card (PivotalStructure C.C) = 2 ∧
      (∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
      ¬ AdmitsSphericalStructure C.C :=
  from_category (WZW.quantumModel typeA 4) labels powerClass powerClass_bijective
    powerClass_add val_powerClass (r := reversedRibbon) reversed_positive exists_ising_branches

theorem theorem_10_4 :
    ∃ C : Model, C.rank = 24 ∧ C.height = 1 ∧ Nat.card (PivotalStructure C.C) = 2 ∧
      (∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
      ¬ AdmitsSphericalStructure C.C := direct_example.2

theorem theorem_10_4_minimal : IsLeast {d | DirectRank d} 24 :=
  ⟨direct_example.1,fun d => directRank_le d⟩

/-- The dimension check after Theorem 10.4, for every choice of the
ambient ribbon structure on a direct gluing with the adjoint rows. -/
theorem Direct.dimension_zero {M : Witt.Model ℂ} {R : M.C} [MonObj R]
    {e : Fin 3 ≃ SimpleClass (LocalModules R)} {B : Blocks e}
    (G : Direct B) (V : AdjointRows.Embedding e) (r : RibbonStructure B.D.C) :
    ribbonTrace ℂ r B.A (𝟙 B.A) = 0 :=
  dimension_zero_of_nonspherical B.A B.lag.1 B.D.nd (G.of_adjoint V).2.2.2.2 r

end CatLib.PivotalHeight
