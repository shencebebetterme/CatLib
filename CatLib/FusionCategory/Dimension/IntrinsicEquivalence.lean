/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:58:41 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.FusionCategory.Dimension.TotalPositivity
public import CatLib.NumberTheory.TotalPositivitySum
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Invariance and comparison of intrinsic categorical dimensions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
  (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep)

/-- A linear tensor equivalence preserves the sum of squared norms without matching the
two choices of double-dual comparisons. -/
theorem categoricalDimOfIso_equivalence (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k] :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let q := SimpleClass.equivOfEquivalence E
  obtain ⟨ψ,-⟩ := exists_natIso_extending_simples k (F := doubleDual D) t
  unfold categoricalDimOfIso
  apply Fintype.sum_equiv q
  intro i
  let := simple_obj E.functor i.rep
  let m := ψ.app (E.functor.obj i.rep)
  exact (squaredNormOfIso_map k E.functor (s i) m).symm.trans
    (squaredNormOfIso_congr k (SimpleClass.mapRepIso E.functor i) (t (q i)) m).symm

/-- Every conjugate of the categorical dimension is positive. -/
theorem categoricalDimOfIso_totallyPositive [CharZero k] :
    IsTotallyPositiveAlgebraic (categoricalDimOfIso k s) := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass k⟩
  exact IsTotallyPositiveAlgebraic.sum (fun i => (squaredNormOfIso_totallyPositive k s i).1)

/-- Taking the positive square roots is legitimate over any algebraically closed field of
characteristic zero, by embedding its algebraic part in ℂ. -/
theorem categoricalDimOfIso_eq_of_sq_eq [CharZero k]
    (eq : (categoricalDimOfIso k s)^2 = (categoricalDimOfIso k t)^2) :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  have h (b : Bool) : IsTotallyPositiveAlgebraic (if b then categoricalDimOfIso k s else categoricalDimOfIso k t) := by
    cases b <;> simp [categoricalDimOfIso_totallyPositive]
  have nz := (IsTotallyPositiveAlgebraic.sum h).ne_zero
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true] at nz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same | neg
  · exact same
  · exfalso
    apply nz
    simp [neg]

namespace FusionCategory
variable {k}

/-- Invariance under linear monoidal equivalence. -/
theorem intrinsicDim_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  rw [intrinsicDim_eq k C (simpleDoubleDualIso k), intrinsicDim_eq k D (simpleDoubleDualIso k)]
  exact categoricalDimOfIso_equivalence k (simpleDoubleDualIso k) (simpleDoubleDualIso k) e

/-- Positivity selects the square root without a pivotal structure. -/
theorem intrinsicDim_eq_of_sq_eq [CharZero k] (h : TensorCategory.globalDim k C ^ 2 = TensorCategory.globalDim k D ^ 2) :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  rw [intrinsicDim_eq k C (simpleDoubleDualIso k), intrinsicDim_eq k D (simpleDoubleDualIso k)] at h ⊢
  exact categoricalDimOfIso_eq_of_sq_eq k (simpleDoubleDualIso k) (simpleDoubleDualIso k) h

end FusionCategory
end CatLib
