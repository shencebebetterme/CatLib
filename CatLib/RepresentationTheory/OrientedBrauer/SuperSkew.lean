/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:31 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SuperEvaluation

/-! # Alternating forms at all integral superdimensions

A skew form on 2p even and q odd coordinates is obtained from the
hyperbolic double of p even lines and q copies of the odd line.
At a fixed parameter, increasing p by n and q by 2n gives as many
even summands as needed for the permutation obstruction.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

local instance skewSplit : IsIdempotentComplete (SVec k) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intros
  infer_instance

variable (p q : ℕ)

/-- A graded skew form with a symmetric odd part. -/
def superSkew : SignedForm (2 * (p:k) - q) (-1) (SVec k) :=
  (((SignedForm.unit k (SVec k)).copies p).double.sum
    ((oddForm k).copies q)).reparam (by ring)

abbrev evaluateSuperSp : DeligneSp (2 * (p:k) - q) ⥤ SVec k :=
  (superSkew k p q).realize

def superSpGenerator :
    (evaluateSuperSp k p q).obj (standard (2 * (p:k) - q) (-1)) ≅ (superSkew k p q).X :=
  (superSkew k p q).restriction.app (positive _ _)

private def skewLines {n : ℕ} (le : n ≤ p) {W : Bool → SVec k}
    (e : W true = ⨁ fun _ : Bool => ⨁ fun _ : Fin p => 𝟙_ (SVec k)) :
    OrthogonalLines (⨁ W) n := by
  let E := fun _ : Bool => ⨁ fun _ : Fin p => 𝟙_ (SVec k)
  exact OrthogonalLines.ofUnitSummand (Y := ⨁ W) (Fin.castLEEmb le)
    (biproduct.ι E true ≫ (eqToIso e).inv ≫ biproduct.ι W true)
    (biproduct.π W true ≫ (eqToIso e).hom ≫ biproduct.π E true)
    (by simp; rfl)

omit [IsAlgClosed k] in
theorem superUnit_nonzero : ¬ IsZero (𝟙_ (SVec k)) := by
  let := FusionCategory.simpleUnit (C := SVec k) k
  exact Simple.not_isZero _

theorem skew_no_relation (n : ℕ) : ¬ HasRelation k (standard (2 * (p:k) - q) (-1)) n := by
  have eq : 2 * (p:k) - q = 2 * ((p+n : ℕ) : k) - (q+2*n : ℕ) := by push_cast; ring
  rw [eq]
  intro h
  have d : OrthogonalLines (superSkew k (p+n) (q+2*n)).X n :=
    skewLines k (p+n) (Nat.le_add_left n p) rfl
  exact (h.map (evaluateSuperSp k _ _)).bound (superUnit_nonzero k)
    (d.ofIso (superSpGenerator k _ _))

theorem evaluateSuperSp_not_faithful : ¬ (evaluateSuperSp k p q).Faithful :=
  not_faithful_of_no_relation (skew_no_relation k p q) _
    (FiniteTensorCategory.growth k (SVec k))

end CatLib.OrientedBrauer
