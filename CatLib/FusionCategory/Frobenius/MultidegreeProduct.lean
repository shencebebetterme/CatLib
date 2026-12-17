/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:27:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MultidegreeQuotient
public import CatLib.FusionCategory.Frobenius.BraidedCoinvariants

/-!
# Multiplication on multidegree pieces

Concatenating two colored words gives a representative of their product in
the total quotient. Its content is the sum of the two original contents.
The map of words onto that piece is epic, so the induced multiplication is
epic as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {n m : ℕ}

/-- Concatenation with the rightmost slot indexed by zero. -/
def concat (u : Fin n → I) : {m : ℕ} → (Fin m → I) → (Fin (n + m) → I)
  | 0, _ => u
  | _ + 1, v => append (concat u (v ∘ Fin.succ)) (v 0)

theorem content_succ (w : Fin (n + 1) → I) (i : I) :
    content w i = (if w 0 = i then 1 else 0) + content (w ∘ Fin.succ) i := by
  simp only [content, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ,
    Function.comp_apply]

theorem content_concat (u : Fin n → I) (v : Fin m → I) :
    content (concat u v) = content u + content v := by
  induction m with
  | zero =>
    funext i
    simp [concat, content, Fintype.card_subtype]
  | succ m ih =>
    funext i
    rw [Pi.add_apply, content_succ, content_succ v]
    change (if v 0 = i then 1 else 0) + content (concat u (v ∘ Fin.succ)) i = _
    rw [ih, Pi.add_apply, add_left_comm]

variable {C : Type*} [Category* C] [MonoidalCategory C] (F : I → C)

/-- Parenthesize the two words as one left-associated word. -/
def concatIso (u : Fin n → I) : {m : ℕ} → (v : Fin m → I) →
    (word F u ⊗ word F v ≅ word F (concat u v))
  | 0, _ => ρ_ _
  | _ + 1, v => (α_ _ _ _).symm ≪≫ whiskerRightIso (concatIso u (v ∘ Fin.succ)) (F (v 0))

variable [Abelian C] [BraidedCategory C] [RigidCategory C] [Fintype I] [HasBiproduct F]

local notation "Q" => (⨁ F)
local notation "B" => BraidCoinvariants.obj Q
local notation "π" => BraidCoinvariants.π Q
local notation "μ" => BraidCoinvariants.mul Q

omit [Fintype I] in
theorem toQuotient_succ (w : Fin (n+1) → I) :
    toQuotient F w = (toQuotient F (w ∘ Fin.succ) ⊗ₘ biproduct.ι F (w 0)) ≫
      BraidCoinvariants.append Q n := by
  rw [toQuotient, incl, toQuotient, ← tensorHom_comp_whiskerRight, Category.assoc,
    BraidCoinvariants.π_append]

omit [Fintype I] in
/-- Multiplication on the total quotient is concatenation on any two colored words. -/
@[reassoc]
theorem toQuotient_mul (u : Fin n → I) (v : Fin m → I) :
    (toQuotient F u ⊗ₘ toQuotient F v) ≫ μ n m =
      (concatIso F u v).hom ≫ toQuotient F (concat u v) := by
  induction m with
  | zero =>
    have h : toQuotient F v = π 0 := by simp [toQuotient, incl]
    rw [h, tensorHom_def, Category.assoc, BraidCoinvariants.mul_unit]
    exact rightUnitor_naturality _
  | succ m ih =>
    rw [toQuotient_succ F v, ← tensorHom_comp_whiskerLeft, Category.assoc,
      BraidCoinvariants.mul_append, associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight_assoc, ih, ← whiskerRight_comp_tensorHom_assoc]
    rw [concatIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
      toQuotient_succ F (n := n+m) (concat (m := m+1) u v)]
    rfl

variable [MonoidalPreadditive C]

omit [RigidCategory C] in
@[reassoc (attr := simp)]
theorem wordQuotient_fromPiece (u : Fin n → I) :
    wordQuotient F u ≫ fromPiece F n (content u) = toQuotient F u := by
  rw [wordQuotient, Category.assoc, toPiece, fromPiece, image.fac, toQuotient_projector,
    ite_eq_left rfl]

/-- Multiply two homogeneous components using the total-degree product. -/
def pieceMul (n m : ℕ) (c d : I → ℕ) :
    piece F n c ⊗ piece F m d ⟶ piece F (n+m) (c+d) :=
  (fromPiece F n c ⊗ₘ fromPiece F m d) ≫ μ n m ≫ toPiece F (n+m) (c+d)

@[reassoc]
theorem wordQuotient_pieceMul (u : Fin n → I) (v : Fin m → I) :
    (wordQuotient F u ⊗ₘ wordQuotient F v) ≫ pieceMul F n m (content u) (content v) =
      (concatIso F u v).hom ≫ toQuotient F (concat u v) ≫
        toPiece F (n+m) (content u + content v) := by
  rw [pieceMul, tensorHom_comp_tensorHom_assoc, wordQuotient_fromPiece, wordQuotient_fromPiece,
    toQuotient_mul_assoc]

/-- Each multiplication between actual contents is epic. -/
theorem epi_pieceMul (u : Fin n → I) (v : Fin m → I) :
    Epi (pieceMul F n m (content u) (content v)) := by
  have he : Epi ((concatIso F u v).hom ≫ toQuotient F (concat u v) ≫
      toPiece F (n+m) (content u + content v)) := by
    rw [← content_concat]
    change Epi ((concatIso F u v).hom ≫ wordQuotient F (concat u v))
    infer_instance
  exact epi_of_epi_fac (wordQuotient_pieceMul F u v)

omit [Fintype I] [MonoidalPreadditive C] [Abelian C] [BraidedCategory C] in
private theorem tensor_epi {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ T) [Epi f] [Epi g] :
    Epi (f ⊗ₘ g) := by
  let := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction Z (Zᘁ))
  let := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁY) Y)
  have : Epi (f ▷ Z) := (tensorRight Z).map_epi _
  have : Epi (Y ◁ g) := (tensorLeft Y).map_epi _
  rw [tensorHom_def]
  infer_instance

/-- The total product of the two pieces already lies in their sum component. -/
theorem pieceMul_fromPiece (u : Fin n → I) (v : Fin m → I) :
    pieceMul F n m (content u) (content v) ≫ fromPiece F (n+m) (content u + content v) =
      (fromPiece F n (content u) ⊗ₘ fromPiece F m (content v)) ≫ μ n m := by
  have := tensor_epi (wordQuotient F u) (wordQuotient F v)
  apply (cancel_epi (wordQuotient F u ⊗ₘ wordQuotient F v)).mp
  rw [wordQuotient_pieceMul_assoc, tensorHom_comp_tensorHom_assoc,
    wordQuotient_fromPiece, wordQuotient_fromPiece, toQuotient_mul]
  rw [toPiece, fromPiece, image.fac, toQuotient_projector, content_concat, ite_eq_left rfl]

end CatLib.Frobenius.ColoredBraid
