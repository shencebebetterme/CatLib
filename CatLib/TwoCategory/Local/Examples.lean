/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:11:30 +08:00
-/
module

public import CatLib.TwoCategory.Local.Modularity
public import CatLib.Models.Fibonacci.Modular
public import CatLib.FusionCategory.SuperWitt.OddLineLabels

/-! # Fibonacci and super vector spaces give different local loop categories -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

/-- The Fibonacci S-matrix gives an explicit equivalence to Vec. -/
def fibonacciLoops :
    letI := regularSymmetric ℂ Fibonacci.Category
    LinearBraidedEquivalence ℂ (EndMonoidal (regular ℂ Fibonacci.Category)) (FGModuleCat.{0} ℂ) :=
  loopsVec ℂ Fibonacci.Category
    (Fibonacci.ribbon.isMugerNondegenerate_of_isModular ℂ Fibonacci.modular)

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The odd and even lines give distinct simple local endofunctors. -/
theorem super_nontrivial :
    ¬ Subsingleton (SimpleClass (regular k (SVec k) ⟶ regular k (SVec k))) := by
  let := SVec.oddLine_simple k
  let := FusionCategory.simpleUnit (C := SVec k) k
  let E := symmetricLabels k (SVec k)
  intro h
  let a := SimpleClass.of (SVec.oddLine k)
  let b := SimpleClass.of (𝟙_ (SVec k))
  have e : a = b := E.symm.injective (h.elim _ _)
  exact SVec.oddLine_not_unit k (SimpleClass.of_eq_iff.mp e)

/-- Super vector spaces cannot give a Lagrangian algebra in 2Vect. -/
theorem super_no_biequivalence :
    ¬ Nonempty (Biequivalence (BraidedModCat.{u,u+1} k (SVec k)) (TwoVect.{u,u+1} k)) := by
  rintro ⟨e⟩
  let : SimpleObject (regular k (SVec k)) :=
    (simple_regular_iff k _).mpr (FusionCategory.simpleUnit k)
  exact super_nontrivial k
    (Nat.card_eq_one_iff_unique.mp (rank_one_of_biequivalence e (regular k (SVec k)))).1

end CatLib.TwoCategory.TwoVect.BraidedModCat
