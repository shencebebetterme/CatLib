/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.Census.Relabeling
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryResult

/-! # Categorical validity of the square filters in the ordinary census -/
@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
namespace Papers.Rank4

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

export CatLib.RankFour.Census (category_admissibleSquares)

/-- The absence of nonunit tensor-invertible simples implies the census test
for the absence of an isolated square equal to the tensor unit. -/
theorem category_noInvertible (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (noninv : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ → ¬IsTensorInvertible i.rep) :
    noInvertible (Parameters.read (ordinaryTensor e)) = true := by
  let p := Parameters.read (ordinaryTensor e)
  have h := category_admissibleSquares sd e hu noninv
  change decide ((p.b=0 ∧ p.c=0 → p.a=1) ∧ (p.d=0 ∧ p.h=0 → p.g=1) ∧
    (p.f=0 ∧ p.i=0 → p.j=1))=true at h
  obtain ⟨ha,hg,hj⟩ := of_decide_eq_true h
  apply decide_eq_true
  change ¬(p.a=0 ∧ p.b=0 ∧ p.c=0) ∧ ¬(p.d=0 ∧ p.g=0 ∧ p.h=0) ∧ ¬(p.f=0 ∧ p.i=0 ∧ p.j=0)
  exact ⟨fun ⟨a,b,c⟩ => by have := ha ⟨b,c⟩; omega,
    fun ⟨d,g,h⟩ => by have := hg ⟨d,h⟩; omega,
    fun ⟨f,i,j⟩ => by have := hj ⟨f,i⟩; omega⟩

end Papers.Rank4
