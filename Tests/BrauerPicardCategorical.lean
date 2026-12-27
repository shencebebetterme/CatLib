/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:17:02 +08:00
-/
import CatLib.FusionCategory.Morita.BrauerPicardCenter
import CatLib.FusionCategory.Morita.BrauerPicardUnit
import CatLib.FusionCategory.Morita.BrauerPicardPentagon

/-! # Brauer–Picard pairings, tetrahedra and pentagons -/

open CategoryTheory MonoidalCategory CatLib CatLib.BrauerPicard
noncomputable section
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

section
variable [IsAlgClosed k] [CharZero k] {M N P : BrauerPicard k C}

example : IsCategoricalGroup (BrauerPicard k C) := isCategoricalGroup k C
example : (centerEquivalence k C).functor.Monoidal := inferInstance
example : Aut (𝟙_ (BrauerPicard k C)) ≃* (Skeleton (Center C))ˣ := unitAut k C

example (f : M ⊗ N ⟶ P) : ∃ T : Pairing M N P, ofProduct T = f :=
  ofProduct_surjective f

/-- The unit triangle lifts to a balanced bimodule isomorphism for any product. -/
example (T : Pairing M N P) : Nonempty (Cell (rightAction M) T (leftAction N) T) := by
  apply (nonempty_cell_iff _ _ _ _).mpr
  erw [ofProduct_leftAction,ofProduct_rightAction,triangle_assoc]
  rfl
end

variable {ι : Type} [Preorder ι] (x : PreSimplex k C ι)
    {i j l m n o : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (t : n ≤ o)

example (y : PreSimplex k C ι) (z : kˣ)
    (h : y.PentagonAt p q r s z) : y.defect i j l m n = z := y.defect_eq h

include p q r s in
/-- A uniform rescaling contributes one inverse factor to the defect. -/
example (z : kˣ) :
    (x.rescale (fun _ _ _ _ => z)).defect i j l m n = x.defect i j l m n / z := by
  rw [x.defect_rescale _ p q r s,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  group

include p q r s t in
example : x.defect i l m n o * x.defect i j l n o * x.defect i j l m n =
    x.defect j l m n o * x.defect i j m n o * x.defect i j l m o :=
  x.defect_cocycle p q r s t

#print axioms BrauerPicard.centerEquivalence_monoidal
#print axioms BrauerPicard.productEquiv
#print axioms BrauerPicard.nonempty_cell_iff
#print axioms BrauerPicard.Cell.existsUnique_smul
#print axioms BrauerPicard.PreSimplex.defect_cocycle
#print axioms BrauerPicard.PreSimplex.defect_rescale
