/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates
public import CatLib.Models.RankFour.Membership
public import CatLib.Classification.RankFour.SphericalDescent

/-! # Recognition of the four primitive survivors in Table 1 -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

private def parameterTable (P : Parameters) : FusionTable 4 := fun i j k => (P.tensor i j k).toNat

private theorem primitive_model_check :
    primitiveModels.all (fun P => [Model.adjointSU2Level7,.haagerupH1,.fibonacciSquared,.adjointE8].any
      (fun m => decide (m.table.Isomorphic (parameterTable P))))=true := by
  decide +kernel

/-- Identify the based-ring isomorphism, including the relabeling of
the adjoint E₈ model, from the canonical tensor of the category. -/
theorem represents_of_primitiveModels {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (member : Parameters.read (ordinaryTensor e) ∈ primitiveModels) :
    ∃! m : Model, m.Represents C := by
  obtain ⟨m,_,iso⟩ := List.any_eq_true.mp (List.all_eq_true.mp primitive_model_check _ member)
  have eq : parameterTable (Parameters.read (ordinaryTensor e))=categoryTable ℂ e := by
    funext i j k
    unfold parameterTable
    rw [read_ordinaryTensor sd e hu]
    rfl
  exact Model.unique_of_represents e ((m.represents_iff e).mpr (eq ▸ of_decide_eq_true iso))

end Papers.Rank4
