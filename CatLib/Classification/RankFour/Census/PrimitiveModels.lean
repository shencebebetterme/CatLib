/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.Census.DNumberObstruction
public import CatLib.Classification.RankFour.Census.Domains
public import CatLib.Models.RankFour.Membership
public import CatLib.Classification.RankFour.RTwoObstruction

/-! # Recognition of the four primitive survivors in Table 1

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§5–6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.Census
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- The four canonical primitive models, before relabeling. -/
def primitiveModels : List Parameters :=
  [⟨0,0,1,1,1,0,1,1,1,1⟩, ⟨0,0,1,1,1,1,1,1,2,2⟩, ⟨1,0,0,0,1,1,1,0,1,1⟩,
   ⟨1,0,0,0,1,1,1,1,2,3⟩]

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

/-- In the short search only the four model rows, six failed d-number
tests and the initial quadratic row need to be considered. -/
private theorem short_test :
    shortCandidates.all (fun P =>
      decide (P ∈ primitiveModels ∨ coefficients (gramEntries P) ∈ forbidden ∨
        P = ⟨1,1,2,2,2,2,2,2,3,3⟩)) = true := by
  decide +kernel

/-- An actual category in the short search realizes exactly one model.
The last exceptional quadratic row is excluded by the fourth indicator. -/
theorem classification_of_short_candidate {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (member : Parameters.read (ordinaryTensor e) ∈ shortCandidates) :
    ∃! m : Model, m.Represents C := by
  apply represents_of_primitiveModels sd e hu
  exact (of_decide_eq_true (List.all_eq_true.mp short_test _ member)).resolve_right
    (not_or.mpr ⟨avoids_forbidden sd e hu,RTwo.read_ne sd e hu p hs⟩)

end CatLib.RankFour.Census
