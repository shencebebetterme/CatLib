/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:29:27 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The pentagon as an identity of matrices on three vertex slots

Keeping the four input labels, output and boundary channels fixed
leaves three vertex slots on each side. In the three-move path the
operators act on adjacent pairs `12, 23, 12`. The short path acts on
`23`, swaps the first two slots, then acts on `23` again. These
formulas allow cancellation of arbitrary basis changes on the internal
vertices by matrix multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix
open scoped Kronecker

abbrev SlotPair (M R : Type) := Matrix (M × M) (M × M) R
abbrev SlotTriple (M R : Type) := Matrix (M × M × M) (M × M × M) R
abbrev Blocks (I M R : Type) := I → I → I → I → I → I → SlotPair M R

namespace Slots
variable {M R : Type} [Fintype M] [DecidableEq M] [CommRing R]

/-- Apply `A` on the first two slots, leaving the last one unchanged. -/
def first (A : SlotPair M R) : SlotTriple M R :=
  reindexRingEquiv R (Equiv.prodAssoc M M M) (A ⊗ₖ (1 : Matrix M M R))

/-- Apply `A` on the last two slots, leaving the first one unchanged. -/
def last (A : SlotPair M R) : SlotTriple M R := (1 : Matrix M M R) ⊗ₖ A

/-- Swap the two independent vertex slots in the middle of the short path. -/
def swap : SlotTriple M R := of fun i j => if (i.2.1,i.1,i.2.2) = j then 1 else 0

theorem first_apply (A : SlotPair M R) (i j k u v w : M) :
    first A (i,j,k) (u,v,w) = if k = w then A (i,j) (u,v) else 0 := by
  change A (i,j) (u,v) * (1 : Matrix M M R) k w = _
  simp [Matrix.one_apply]

omit [Fintype M] in
theorem last_apply (A : SlotPair M R) (i j k u v w : M) :
    last A (i,j,k) (u,v,w) = if i = u then A (j,k) (v,w) else 0 := by
  change (1 : Matrix M M R) i u * A (j,k) (v,w) = _
  simp [Matrix.one_apply]

/-- The three-step recoupling contracts the three outgoing slots of the
first two matrices. -/
theorem long_apply (A B C : SlotPair M R) (i j k l m n : M) :
    (first A * (last B * first C)) (i,j,k) (l,m,n) =
      ∑ u, ∑ v, ∑ w, A (i,j) (u,v) * B (v,k) (w,n) * C (u,w) (l,m) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,first_apply,last_apply,
    ite_mul,mul_ite,Finset.mul_sum,mul_assoc]

/-- The two-step recoupling has one contracted vertex index. -/
theorem short_apply (A B : SlotPair M R) (i j k l m n : M) :
    (last A * ((swap : SlotTriple M R) * last B)) (i,j,k) (l,m,n) =
      ∑ g, A (j,k) (l,g) * B (i,g) (m,n) := by
  have h (x : M × M × M) : ((swap : SlotTriple M R) * last B) x (l,m,n) = last B (x.2.1,x.1,x.2.2) (l,m,n) := by
    simp [Matrix.mul_apply,swap,ite_mul]
  rw [Matrix.mul_apply]
  simp [h,Fintype.sum_prod_type,last_apply,ite_mul,mul_ite]

variable (U V W : Matrix M M R)

omit [DecidableEq M] in
/-- A tensor product of three basis changes can be grouped either way. -/
theorem assoc :
    reindexRingEquiv R (Equiv.prodAssoc M M M) ((U ⊗ₖ V) ⊗ₖ W) = U ⊗ₖ (V ⊗ₖ W) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  exact mul_assoc (U i l) (V j m) (W k n)

theorem swap_mul :
    swap * (U ⊗ₖ (V ⊗ₖ W)) = (V ⊗ₖ (U ⊗ₖ W)) * swap := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [Matrix.mul_apply,swap,ite_mul,mul_ite,Fintype.sum_prod_type,
    Prod.mk.injEq,ite_and,mul_left_comm]

variable {U V W} {A B : SlotPair M R} {P Q : Matrix M M R}

/-- An intertwiner on the first pair remains an intertwiner when the
third vertex changes by the same matrix on both sides. -/
theorem first_mul (h : A * (U ⊗ₖ V) = (P ⊗ₖ Q) * B) (W : Matrix M M R) :
    first A * (U ⊗ₖ (V ⊗ₖ W)) = (P ⊗ₖ (Q ⊗ₖ W)) * first B := by
  rw [first,first,← assoc,← assoc P Q W,← map_mul,← map_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,h,one_mul,mul_one]

/-- The corresponding intertwiner in the last two slots. -/
theorem last_mul (h : A * (U ⊗ₖ V) = (P ⊗ₖ Q) * B) (W : Matrix M M R) :
    last A * (W ⊗ₖ (U ⊗ₖ V)) = (W ⊗ₖ (P ⊗ₖ Q)) * last B := by
  rw [last,last,← mul_kronecker_mul,← mul_kronecker_mul,h,one_mul,mul_one]

end Slots

variable {I M R : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [CommRing R] {N : Rules I M}

open Slots

/-- Long and short composites around the pentagon expressed in vertex slots. -/
def BlockPentagon (F : Blocks I M R) : Prop :=
  ∀ a b c d e x p z t,
    ∑ y, first (F a b c p x y) * (last (F a y d e p t) * first (F b c d t y z)) =
      last (F x c d e p z) * (swap * last (F a b z e x t))

/-- The block from intermediate label `x` to `y` in the associator. -/
def Recoupling.forward (A : N.Recoupling R) : Blocks I M R :=
  fun a b c d x y => of fun i j => A.F a b c d (x,i) (y,j)

/-- The reverse block, indexed in the same order of labels as `forward`. -/
def Recoupling.backward (A : N.Recoupling R) : Blocks I M R :=
  fun a b c d x y => of fun j i => A.G a b c d (x,i) (y,j)

theorem Recoupling.blockPentagon (A : N.Recoupling R) : BlockPentagon A.forward := by
  intro a b c d e x p z t
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [Matrix.sum_apply,long_apply,short_apply,forward,of_apply]
  simpa only [Path,Fintype.sum_prod_type] using A.pentagon a b c d e x p z t i j k l m n

end CatLib.FusionMultiplicity.Rules
