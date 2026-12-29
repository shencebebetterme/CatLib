/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:53:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Grothendieck
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Finite biproducts in the Grothendieck ring

Extracted from `CatLib.TensorCategory.Equivariantization.FPDim`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace GrothendieckRing

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- The class of a finite biproduct is the sum of the classes of its terms.
Split off one projection at a time, using its kernel to omit that summand. -/
theorem of_biproduct {J : Type*} [Fintype J] (V : J → C) :
    of (⨁ V) = ∑ j, of (V j) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    have z : IsZero (⨁ V) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j => isEmptyElim j)
    rw [of_isZero z, Fintype.sum_empty]
  | inr h =>
    let i := h.some
    let p := biproduct.π V i
    have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel _ }
    let : Fintype {j : J // j = i} := Subtype.fintype (fun j => j = i)
    have sum := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) (fun j => of (V j))
    rw [Fintype.sum_unique] at sum
    calc
      of (⨁ V) = of (kernel p) + of (V i) := of_shortExact _ ex
      _ = of (V i) + ∑ j : {j // j ≠ i}, of (V j.val) := by
        rw [add_comm, of_iso (kernelBiproductπIso V i), of_biproduct]
        rfl
      _ = ∑ j, of (V j) := sum
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

end GrothendieckRing

end CatLib
