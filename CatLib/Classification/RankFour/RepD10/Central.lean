/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:40:38 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Table
import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # The transparent pointed part of the order-ten dihedral rule

Since the adjoint subcategory is the whole category, every invertible
object centralizes the category. Both invertibles stabilize the first
doublet, so the transparent pointed part is Tannakian.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory ClosedSimpleClasses Finset
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable k e = RankFour.Model.repD10.table)
local notation "P" => invertibles k C

include h

theorem transparent : (P) ≤ centralizerClasses k (⊤ : ObjectProperty C) :=
  diagonalSupport.transparent h

theorem not_nondegenerate : ¬ IsMugerNondegenerate C := by
  let := SimpleClass.fintype k C
  intro nd
  have inv : (P).mem (e 1) := (invertible_iff h (e 1)).mpr (Or.inr rfl)
  have tr := transparent h inv
  have eq := (isMugerNondegenerate_iff k).mp nd (e 1) (fun j => tr j.rep trivial)
  have u := (RankFour.Model.repD10.table_laws.simple_labels k e h).1
  exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (eq.trans u.symm))

variable [Fintype (SimpleClass C)]

theorem pointed_mass : (P).fpDim = 2 := by
  have z : univ.filter (P).mem = {e 0, e 1} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact invertible_iff h i
  rw [fpDim_eq_sum,z]
  norm_num [fpDim h,dimensions]

theorem pointed_tannakian [CharZero k] : (P).Tannakian :=
  diagonalSupport.pointed_tannakian h (e 2) (fixes h)

end CatLib.RankFour.RepD10
