/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:34:07 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalRegular
public import CatLib.CategoryTheory.Homological.Relative.FreeSummand

/-! # Blocks and the relative projective cover (FGS Lemma 5.4 and Proposition 5.5)

The counit gives an intrinsic criterion on any summand, without fixing
a Krull–Schmidt decomposition or imposing algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "a₀" => adjunction k H
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "I₀" => CategoryTheory.Functor.obj (U) (I)
local notation "A" => regularBimodule k H
local notation "E" => augmentation k H
local notation "ι₀" => unitIso k H
local notation "i₀" => regularIso k H
open Module
variable {X : FiniteModuleRep k (H ⊗[k] H)}
  (r : Retract X (regularBimodule k H))

omit [FiniteDimensional k H] in
theorem unit_rank : finrank k (J ⟶ J) = 1 :=
  (End.linearEquiv (R := k) (X := 𝟙_ (C))).finrank_eq.symm.trans
    (Module.finrank_of_bijective_algebraMap (RingCategory.unit_scalars (k := k) («C» := C)))

omit [FiniteDimensional k H] in
theorem restriction_rank : finrank k (I₀ ⟶ I₀) = 1 :=
  (Linear.homCongr k (ι₀) (ι₀)).finrank_eq.trans (unit_rank k H)

include r in
theorem block_projective : IsProjectiveRelativeTo (U) X :=
  (regular_projective k H).of_retract r

/-- Every morphism from a bimodule summand of `H` to `k ⊠ k` is a
scalar multiple of the restriction of the counit. -/
theorem block_scalar (g : X ⟶ I) :
    ∃ x : k, x • (r.i ≫ E) = g := by
  have h := free_summand_scalar (a₀) k (restriction_rank k H)
    (r.trans (Retract.ofIso (i₀).symm)) g
  simpa only [Retract.trans_i, Retract.ofIso, Iso.symm_hom, assoc, augmentation] using h

/-- FGS Proposition 5.5 in the counit formulation. -/
theorem block_cover_iff :
    IsRelativeCover (U) (r.i ≫ E) ↔ Indecomposable X ∧ r.i ≫ E ≠ 0 := by
  have h := free_summand_cover_iff (a₀) k (restriction_rank k H)
    (r.trans (Retract.ofIso (i₀).symm)) (LocallyFinite.finite_length (k := k) _)
  simpa only [Retract.trans_i, Retract.ofIso, Iso.symm_hom, assoc, augmentation] using h

/-- Existence of the principal summand, and of its relative cover map. -/
theorem exists_block_cover :
    ∃ (X : T) (r : Retract X (A)), IsRelativeCover (U) (r.i ≫ E) := by
  let := augmentation_split k H
  exact exists_cover_retract (regular_projective k H) (E)
    (LocallyFinite.finite_length (k := k) _)

theorem block_rank (ind : Indecomposable X) (ne : r.i ≫ E ≠ 0) :
    finrank k (X ⟶ I) = 1 :=
  ((block_cover_iff k H r).mpr ⟨ind, ne⟩).finrank_hom (a₀) k
    (restriction_rank k H) (LocallyFinite.finite_length (k := k) _)

end Diagonal

end CatLib.FiniteModuleRep
