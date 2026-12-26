/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Commutation relations in the Drinfeld double and its group-like elements: the relations between
the linear forms and the algebra, products with group-like elements, the antipode on the two
factors, and the double of a group algebra.
-/
public import CatLib.HopfAlgebra.DoubleHopf
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

@[expose] public section
/-! # Commutation relations and group-like elements in the Drinfeld double -/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section GroupLike

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

include hT in
/-- An inverse of the antipode agrees with the antipode on group-like elements. -/
theorem antipodeInv_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h) :
    T h = antipode k h := by
  rw [← hT (antipode k h), hh.antipode_antipode]

/-- The product of the Drinfeld double with a group-like element `h` in the first factor:
`(f ⊗ h) (g ⊗ x) = f * g (T h * · * h) ⊗ h * x`. -/
theorem doubleMul_tmul_tmul_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h)
    (f g : Dual k H) (x : H) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      (f * translate k (T h) h g) ⊗ₜ[k] (h * x) := by
  rw [doubleMul_tmul_tmul hT hT' f g h x (Finset.univ : Finset Unit) (fun _ => h) (fun _ => h)
    (fun _ => h) (by simp [hh.comul_eq_tmul_self])]
  simp

/-- The straightening relation of the Drinfeld double for a group-like element `h`:
`(1 ⊗ h) (f ⊗ 1) = f (T h * · * h) ⊗ h`. -/
theorem doubleMul_one_tmul_tmul_one_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h)
    (f : Dual k H) :
    doubleMul k hT hT' (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1) = translate k (T h) h f ⊗ₜ[k] h := by
  rw [doubleMul_tmul_tmul_of_isGroupLikeElem hT hT' hh, one_mul, mul_one]

end GroupLike

end Hopf
