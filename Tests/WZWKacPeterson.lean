import CatLib.Modular.WZW.Charge
import CatLib.Modular.WZW.Tilting

open CatLib.WZW
open scoped Classical

example (t : DynkinType) (k : ℕ) (a : Weight t k) :
    (t.shiftedEquiv k).symm (t.shiftedEquiv k a) = a :=
  Equiv.symm_apply_apply _ _

example (k : ℕ) : IsUnit (DynkinType.F₄.normalizedS k) :=
  DynkinType.F₄.normalizedS_isUnit k

example (t : DynkinType) (k : ℕ) (a b : Weight t k) :
    (t.normalizedS k ^ 2) a b = if t.charge k a = b then 1 else 0 := by
  rw [DynkinType.normalizedS_square]
  change (if b ∈ (t.charge k).toPEquiv a then (1 : ℂ) else 0) = _
  simp

#print axioms DynkinType.shiftedEquiv
#print axioms DynkinType.normalizedS_symmetric
#print axioms DynkinType.normalizedS_unitary
#print axioms DynkinType.normalizedS_square
#print axioms DynkinType.normalizedS_isUnit
#print axioms CatLib.WZW.modularOfAlcove
#print axioms CatLib.WZW.normalizedS_eq
