/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:07:41 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SuperDimension
public import CatLib.RepresentationTheory.OrientedBrauer.PermutationObstruction

/-! # Integral specializations of Brauer categories

At fixed integral rank there are realizations on super spaces with
arbitrarily many even lines, by adding the same number of even and
odd coordinates. Thus no nontrivial normalized permutation relation
can hold on the generator. In contrast such a relation always holds
on its image in any locally finite category of subexponential growth.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

local instance superSplit : IsIdempotentComplete (SVec k) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intros
  infer_instance

variable (p q : ℕ)

/-- Evaluation at the super space with p even and q odd coordinates. -/
abbrev evaluateSuperGL : DeligneGL ((p:k) - q) ⥤ SVec k :=
  realize _ (superSpace k p q)ᘁ ((dimension_iff _ _).mp (dimension_superSpace k p q))

/-- The prescribed image of the standard object. -/
def superGLGenerator :
    (evaluateSuperGL k p q).obj (generator ((p:k) - q)) ≅ superSpace k p q :=
  realizeGenerator _ _ _

/-- Evaluation at the standard orthosymplectic form. -/
abbrev evaluateSuperO : DeligneO ((p:k) - 2 * q) ⥤ SVec k :=
  (superForm k p q).realize

/-- The orthogonal generator goes to the underlying super space. -/
def superOGenerator :
    (evaluateSuperO k p q).obj (standard ((p:k) - 2 * q) 1) ≅ (superForm k p q).X :=
  (superForm k p q).restriction.app (positive _ _)

private def evenLines {m n : ℕ} (h : n ≤ m) {W : Bool → SVec k}
    (e : W true = ⨁ fun _ : Fin m => 𝟙_ (SVec k)) : OrthogonalLines (⨁ W) n :=
  OrthogonalLines.ofUnitSummand (Fin.castLEEmb h)
    ((eqToIso e).inv ≫ biproduct.ι W true) (biproduct.π W true ≫ (eqToIso e).hom)
    (by simp)

omit [IsAlgClosed k] in
private theorem nz : ¬ IsZero (𝟙_ (SVec k)) := by
  let := FusionCategory.simpleUnit (C := SVec k) k
  exact Simple.not_isZero _

/-- The general linear generator satisfies no normalized permutation identity. -/
theorem generator_no_relation (n : ℕ) : ¬ HasRelation k (generator ((p:k) - q)) n := by
  have eq : (p:k) - q = ((p+n : ℕ) : k) - (q+n : ℕ) := by simp
  rw [eq]
  intro h
  have d : OrthogonalLines (superSpace k (p+n) (q+n)) n :=
    evenLines k (Nat.le_add_left n p) rfl
  exact (h.map (evaluateSuperGL k _ _)).bound (nz k)
    (d.ofIso (superGLGenerator k _ _))

/-- Add pairs of even and odd coordinates so that the form stays symmetric. -/
theorem standard_no_relation (n : ℕ) : ¬ HasRelation k (standard ((p:k) - 2 * q) 1) n := by
  have eq : (p:k) - 2 * q = ((p+2*n : ℕ) : k) - 2 * (q+n : ℕ) := by push_cast; ring
  rw [eq]
  intro h
  have d : OrthogonalLines (superForm k (p+2*n) (q+n)).X n :=
    evenLines k (show n ≤ p + 2*n by omega) rfl
  exact (h.map (evaluateSuperO k _ _)).bound (nz k)
    (d.ofIso (superOGenerator k _ _))

/-- Nonfaithfulness at every integral general linear specialization. -/
theorem evaluateSuperGL_not_faithful : ¬ (evaluateSuperGL k p q).Faithful :=
  not_faithful_of_no_relation (generator_no_relation k p q) _
    (FiniteTensorCategory.growth k (SVec k))

/-- Nonfaithfulness at every integral orthosymplectic specialization. -/
theorem evaluateSuperO_not_faithful : ¬ (evaluateSuperO k p q).Faithful :=
  not_faithful_of_no_relation (standard_no_relation k p q) _
    (FiniteTensorCategory.growth k (SVec k))

end CatLib.OrientedBrauer
