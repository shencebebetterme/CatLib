module

public import CatLib.TQFT.Blocks
public import CatLib.Modular.VerlindeInversion
public import CatLib.TensorCategory.Equivariantization.FPDim

/-!
# The handle in the fusion ring and its spectrum

The handle class is `∑ i, [Xᵢ][Xᵢᘁ]`. At a Hopf-link character its value
is the formal codegree `K / dⱼ²`. Here `K` denotes the sum of squared
ribbon dimensions. These are the handle weights in the higher-genus
Verlinde formula. See EGNO §§8.13–14 and Bakalov–Kirillov §5.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace GrothendieckRing
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- The tensor of an ordered word has class the ordered product of its
letters, with no commutativity assumption. -/
theorem of_word (A : List C) :
    of (ModularFunctor.word A) = (A.map of).prod := by
  induction A with
  | nil => exact of_unit
  | cons x A ih =>
    change of (x ⊗ ModularFunctor.word A) = of x * (A.map of).prod
    rw [of_tensor, ih]

/-- Prepending `g` handles multiplies the boundary class by `[H]^g`. -/
theorem of_prepend (H : C) (g : ℕ) (A : List C) :
    of (ModularFunctor.word (List.replicate g H ++ A)) = of H ^ g * (A.map of).prod := by
  rw [of_word, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

end GrothendieckRing

namespace ModularFunctor
open FusionCenter GrothendieckRing
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C

/-- The categorical handle realizes multiplication by `∑ i, [Xᵢ][Xᵢᘁ]`. -/
theorem handle_class :
    of (handle k C) = ∑ i : L, of i.rep * of (i.repᘁ : C) := by
  unfold handle handleObject
  rw [of_biproduct]
  simp only [of_tensor]

variable [IsAlgClosed k] [BraidedCategory C] (r : RibbonStructure C)
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => ∑ i : L, d i ^ 2
local notation "χ" => hopfLinkCharacterOver k r

/-- For an arbitrary object `X`, `S N_X = diag(χⱼ([X])) S`. -/
theorem sMatrix_mul_fusionMatrix (X : C) :
    S * (Nat.castRingHom k).mapMatrix (fusionMatrix k X) =
      Matrix.diagonal (fun j => χ j (of X)) * S := by
  ext j i
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  have h := hopfCharacter_expansion k r j (X ⊗ i.rep)
  rw [of_tensor, map_mul, hopfLinkCharacter_simple_over, mul_assoc,
    div_mul_cancel₀ _ (ribbonDimension_ne_zero_over k r j)] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun l _ =>
    (congrArg (· * (fusionMultiplicity k X i.rep l.rep : k)) (r.sMatrix_comm k j l)).trans
      (mul_comm _ _)

variable (hm : r.IsModular k)
include hm

/-- Evaluate `[H]` in channel `a`. Orthogonality gives `χₐ([H]) = K / dₐ²`. -/
theorem handle_character (a : L) :
    χ a (of (handle k C)) = K / d a ^ 2 := by
  rw [handle_class, map_sum]
  have ortho := sMatrix_orthogonality_over k r hm a a
  rw [ite_eq_left rfl] at ortho
  rw [← ortho, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual k i.rep)
  have ei : of (i.repᘁ : C) = of (fusionDualClass k i).rep := (of_iso e).symm
  rw [map_mul, ei, hopfLinkCharacter_simple_over, hopfLinkCharacter_simple_over,
    ← sMatrix_move_dual_over k r hm, div_mul_div_comm, sq]

/-- Conjugating the actual fusion matrix of the handle by `S` produces
the diagonal matrix of handle eigenvalues. -/
theorem handle_diagonalization :
    S * (Nat.castRingHom k).mapMatrix (fusionMatrix k (handle k C)) * S⁻¹ =
      Matrix.diagonal (fun a : L => K / d a ^ 2) := by
  rw [sMatrix_mul_fusionMatrix, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm)),
    Matrix.mul_one]
  simp_rw [handle_character k r hm]

end ModularFunctor
end CatLib
