/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.ClosedSquare
public import CatLib.Classification.RankFour.SphericalDescent
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryResult

/-! # Categorical validity of the square filters in the ordinary census -/
@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
namespace Papers.Rank4

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every isolated nonunit square in the noninvertible branch has the Fibonacci
coefficient, by applying the rank-two classification inside the category. -/
theorem category_admissibleSquares (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (noninv : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ → ¬IsTensorInvertible i.rep) :
    admissibleSquares (Parameters.read (ordinaryTensor e)) = true := by
  let p := Parameters.read (ordinaryTensor e)
  have tab (i j l : Fin 4) : (categoryTable ℂ e i j l : ℤ) = p.tensor i j l := by
    rw [show p.tensor = _ from read_ordinaryTensor sd e hu]
    rfl
  have unit (j : Fin 4) : categoryTable ℂ e j j 0 = 1 := by
    have h := tab j j 0
    have h' : p.tensor j j 0=1 := by fin_cases j <;> rfl
    exact_mod_cast h.trans h'
  have square (j : Fin 4) (hj : j ≠ 0)
      (closed : ∀ l : Fin 4, l ≠ 0 → l ≠ j → p.tensor j j l=0) : p.tensor j j j=1 := by
    rw [←tab]
    exact_mod_cast RankTwo.closed_square_multiplicity_eq_one e hu hj
      (noninv _ (fun he => hj (e.injective (he.trans hu.symm)))) (unit j) (fun l lu lj => by
        exact_mod_cast (tab j j l).trans (closed l lu lj))
  apply decide_eq_true
  change (_ → p.a=1) ∧ (_ → p.g=1) ∧ (_ → p.j=1)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hb,hc⟩
    apply square 1 (by decide)
    intro l lu lj
    fin_cases l <;> first | contradiction | exact hb | exact hc
  · rintro ⟨hd,hh⟩
    apply square 2 (by decide)
    intro l lu lj
    fin_cases l <;> first | contradiction | exact hd | exact hh
  · rintro ⟨hf,hi⟩
    apply square 3 (by decide)
    intro l lu lj
    fin_cases l <;> first | contradiction | exact hf | exact hi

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
