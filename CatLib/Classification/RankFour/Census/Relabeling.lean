/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Elimination
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.Classification.RankTwo.ClosedSquare

/-! # Permutations and isolated squares in the self-dual census -/

@[expose] public section
namespace CatLib.RankFour.Census

def relabel (k : Fin 6) (p : Parameters) : Parameters :=
  (relabelings p)[k.val]'(by simp [relabelings])

/-- The six permutations of the nonunit labels, extended by fixing the unit. -/
def labelPerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 1 2,
    (Equiv.swap 1 2).trans (Equiv.swap 1 3),
    (Equiv.swap 1 3).trans (Equiv.swap 1 2), Equiv.swap 1 3]

theorem labelPerm_zero (k : Fin 6) : labelPerm k 0 = 0 := by fin_cases k <;> rfl

/-- The ten coefficients read in the new numbering agree with the corresponding
permutation used by the executable census. -/
theorem read_permuted_tensor (k : Fin 6) (p : Parameters) :
    Parameters.read (fun i j l => p.tensor (labelPerm k i) (labelPerm k j) (labelPerm k l)) =
      relabel k p := by
  fin_cases k <;> rfl

theorem mem_relabelings (p q : Parameters) : q ∈ relabelings p ↔ ∃ k, q = relabel k p := by
  constructor
  · intro h
    obtain ⟨i,hi,hq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,by simpa [relabelings] using hi⟩,hq.symm⟩
  · rintro ⟨i,rfl⟩
    exact List.getElem_mem ..

open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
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

end CatLib.RankFour.Census
