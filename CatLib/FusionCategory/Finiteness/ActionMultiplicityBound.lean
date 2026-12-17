/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:30:23 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.FusionRing.Dimension.FixedRankAction
public import CatLib.FusionCategory.Finiteness.ModuleTables

/-! # Finite semisimple module categories of fixed rank

A reciprocal pair of simple objects makes the total action matrix symmetric,
even when the module category is decomposable. The resulting coefficient
bound gives only finitely many numbered tables at each fixed rank.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Module
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [MultifusionCategory k C]
  {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
open scoped Classical
local notation "I" => SimpleClass C
local notation "L" => SimpleClass M
local notation "B" => GrothendieckRing.semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C := C) k)

include ss in
/-- Every matrix coefficient of a finite semisimple action is bounded in terms
of the acting multifusion ring. Neither tensor-unit simplicity nor
indecomposability of the module category is needed. -/
theorem moduleActionMultiplicity_le [Fintype I] [Fintype L] (i : I) (s t : L) :
    finrank k (t.rep ⟶ i.rep ⊙ₗ s.rep) ≤ PositiveModuleBasis.tableBound (B).toPositiveBasis := by
  classical
  let F := moduleActionRepresentation (C := C) k ss
  have onBasis (j : I) : (B).basis j = GrothendieckRing.of j.rep :=
    GrothendieckRing.compositionBasis_apply k j
  have adj (j : I) (a b : L) : F ((B).basis ((B).dual j)) a b = F ((B).basis j) b a := by
    rw [← (B).anti_basis,onBasis]
    change F ((GrothendieckRing.dualHom k (GrothendieckRing.of j.rep)).unop) a b = _
    rw [GrothendieckRing.dualHom_of, MulOpposite.unop_op]
    change moduleActionRepresentation k ss (GrothendieckRing.of _) a b =
      moduleActionRepresentation k ss (GrothendieckRing.of _) b a
    rw [moduleActionRepresentation_of,moduleActionRepresentation_of,moduleActionMatrix_rightDual k ss]
    rfl
  have symm : (F (∑ j, (B).basis j)).IsSymm := by
    ext a b
    change F (∑ j, (B).basis j) b a = F (∑ j, (B).basis j) a b
    simp only [map_sum, Matrix.sum_apply]
    exact (Equiv.sum_comp (B).dual (fun j => F ((B).basis j) b a)).symm.trans
      (Finset.sum_congr rfl fun j _ => adj j b a)
  have entry (j : I) (a b : L) : F ((B).basis j) a b =
      (finrank k (a.rep ⟶ j.rep ⊙ₗ b.rep) : ℤ) := by
    rw [onBasis]; exact congrFun (congrFun (moduleActionRepresentation_of k ss j.rep) a) b
  have h := (B).toPositiveBasis.matrix_entry_le_of_symmetric_sum F
    (fun j a b => (entry j a b).symm ▸ Int.natCast_nonneg _) symm i t s
  rw [entry] at h
  exact_mod_cast h

end CatLib
