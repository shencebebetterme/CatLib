/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:26:45 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Annihilator
public import CatLib.HopfAlgebra.HigherIndicators.Returns
public import CatLib.FusionRing.Grading.MatrixComponents

/-! # Tensor powers and the blocks of the character matrix -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance matrixFusion : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]

variable (X : FiniteModuleRep k H)
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "b" => fusionClassBasis («C» := FiniteModuleRep k H) k
local notation "x₀" => fusionObjectClass k X
local notation "P" => tensorPowerObject X
local notation "G" => FiniteModuleRep.forget k H

local notation "S" => generated k X
local notation "Q" => quotient k (S)

open HigherIndicator MatrixComponents
local notation "I" => SimpleClass (FiniteModuleRep k H)

/-- Left multiplication by the character, in the basis of simple characters. -/
def characterMatrix : Matrix (I) (I) ℤ := Algebra.leftMulMatrix (B).basis (x₀)

theorem characterMatrix_apply (i j : I) :
    characterMatrix k X i j = Module.finrank k (i.rep ⟶ X ⊗ j.rep) := by
  rw [characterMatrix, Algebra.leftMulMatrix_eq_repr_mul]
  change (B).basis.repr ((x₀) * (b) j) i = _
  rw [← fusionObjectClass_rep k j, ← fusionObjectClass_tensor, fusionObjectClass_coord]

/-- KSZ Proposition 5.1, including the zero module. -/
theorem innerFaithful_iff : InnerFaithful k X ↔ Indecomposable (characterMatrix k X) :=
  (innerFaithful_iff_generates k X).trans
    ((B).powerGenerates_iff_indecomposable ⟨_, fusionClassBasis_unit k⟩
      (fusionObjectClass_nonneg k X))

/-- KSZ Proposition 5.2. The equivalence classes give the diagonal blocks. -/
theorem character_blocks :
    ∃ s : Setoid (I), (∀ i j, ¬ s.r i j → characterMatrix k X i j = 0) ∧
      ∀ a, Indecomposable ((characterMatrix k X).submatrix
        (fun i : {i // s.r i a} => i.val) (fun j : {j // s.r j a} => j.val)) :=
  (B).left_blocks ⟨_, fusionClassBasis_unit k⟩ (fusionObjectClass_nonneg k X)

variable [Nontrivial X.V]

theorem class_ne_zero : (x₀) ≠ 0 := by
  intro h
  have w := fp_pos k X
  rw [h,map_zero] at w
  exact lt_irrefl _ w

theorem innerFaithful_iff_short :
    InnerFaithful k X ↔ ∀ i : I, ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card (I) ∧
      ∃ f : i.rep ⟶ (P) n, f ≠ 0 := by
  rw [innerFaithful_iff_generates, (B).powerGenerates_iff_short (fusionClassBasis_unit k)
    (fusionObjectClass_nonneg k X) (class_ne_zero k X)]
  simp only [tensorPower_coeff_iff]

theorem innerFaithful_iff_irreducible :
    InnerFaithful k X ↔ (characterMatrix k X).IsIrreducible :=
  (innerFaithful_iff_generates k X).trans
    ((B).powerGenerates_iff_irreducible (fusionClassBasis_unit k)
      (fusionObjectClass_nonneg k X) (class_ne_zero k X))

theorem order_le_simples [CharZero k] : moduleOrder k X.ρ ≤ Fintype.card (I) := by
  obtain ⟨n,hn,le,h⟩ := (B).short_return (fusionClassBasis_unit k)
    (fusionObjectClass_nonneg k X) (class_ne_zero k X)
  refine (order_le k X.ρ hn ?_).trans le
  have e := tau_mult k X n
  rw [(B).tau_eq_unit_coord (u := fusionUnitClass k) (fusionClassBasis_unit k)] at e
  exact Nat.pos_of_ne_zero (fun z => h (e.trans (by rw [z, Nat.cast_zero])))

end CatLib.HopfImage
