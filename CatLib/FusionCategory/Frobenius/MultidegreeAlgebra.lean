/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:28:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MultidegreeProduct

/-!
# The homogeneous pieces indexed by arbitrary color counts

For each content choose an ordering by enumerating the disjoint union of
the prescribed color fibers. The multiplication on homogeneous objects is
independent of that choice. The ordering is used to prove epimorphy.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} [Fintype I]

/-- Total degree of a multidegree. -/
def weight (c : I → ℕ) := ∑ i, c i

theorem weight_add (c d : I → ℕ) : weight (c+d) = weight c + weight d := by
  simp [weight, Finset.sum_add_distrib]

theorem weight_zero : weight (0 : I → ℕ) = 0 := by simp [weight]

/-- Enumerate the slots of a given content. -/
def slots (c : I → ℕ) : Fin (weight c) ≃ (Σ i, Fin (c i)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, weight])).symm

def representative (c : I → ℕ) : Fin (weight c) → I := fun j => (slots c j).1

@[simp]
theorem content_representative (c : I → ℕ) : content (representative c) = c := by
  funext i
  let e : {x : Σ j, Fin (c j) // x.1 = i} ≃ Fin (c i) :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun y => ⟨⟨i, y⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨j, y⟩, hj⟩
        change j = i at hj
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr ((Equiv.subtypeEquiv (slots c) (fun _ => Iff.rfl)).trans e)).trans
    (Fintype.card_fin _)

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] [BraidedCategory C]
    (F : I → C) [HasBiproduct F]

local notation "Q" => (⨁ F)
local notation "B" => BraidCoinvariants.obj Q
local notation "π" => BraidCoinvariants.π Q
local notation "μ" => BraidCoinvariants.mul Q

/-- The summand indexed by a count vector alone. -/
abbrev grade (c : I → ℕ) := piece F (weight c) c

abbrev includeGrade (c : I → ℕ) : grade F c ⟶ B (weight c) :=
  fromPiece F (weight c) c

@[reassoc]
theorem includeGrade_cast {c d : I → ℕ} (h : c = d) :
    eqToHom (congrArg (grade F) h) ≫ includeGrade F d =
      includeGrade F c ≫ eqToHom (congrArg (B) (congrArg weight h)) := by
  subst d
  simp

private theorem cast_piece {n m : ℕ} (c : I → ℕ) (h : n = m) :
    eqToHom (congrArg (fun t => piece F t c) h) ≫ fromPiece F m c =
      fromPiece F n c ≫ eqToHom (congrArg (B) h) := by
  subst m
  simp

variable [MonoidalPreadditive C] [RigidCategory C]

/-- Multiplication of two arbitrary homogeneous components. -/
def gradedMul (c d : I → ℕ) : grade F c ⊗ grade F d ⟶ grade F (c+d) :=
  pieceMul F (weight c) (weight d) c d ≫
    eqToHom (congrArg (fun t => piece F t (c+d)) (weight_add c d).symm)

instance epi_gradedMul (c d : I → ℕ) : Epi (gradedMul F c d) := by
  have he := epi_pieceMul F (representative c) (representative d)
  rw [content_representative, content_representative] at he
  unfold gradedMul
  infer_instance

@[reassoc]
theorem gradedMul_includeGrade (c d : I → ℕ) :
    gradedMul F c d ≫ includeGrade F (c+d) =
      (includeGrade F c ⊗ₘ includeGrade F d) ≫ μ (weight c) (weight d) ≫
        eqToHom (congrArg (B) (weight_add c d).symm) := by
  have he := pieceMul_fromPiece F (representative c) (representative d)
  rw [content_representative, content_representative] at he
  rw [gradedMul, Category.assoc, includeGrade, cast_piece F _ (weight_add c d).symm,
    ← Category.assoc, he, Category.assoc]

/-- Braided commutativity, including the transport swapping the two contents. -/
theorem braiding_gradedMul (c d : I → ℕ) :
    (β_ (grade F c) (grade F d)).hom ≫ gradedMul F d c =
      gradedMul F c d ≫ eqToHom (congrArg (grade F) (add_comm c d)) := by
  apply (cancel_mono (includeGrade F (d+c))).mp
  rw [Category.assoc, Category.assoc, includeGrade_cast F (add_comm c d), gradedMul_includeGrade,
    gradedMul_includeGrade_assoc, ← braiding_naturality_assoc,
    reassoc_of% (BraidCoinvariants.braiding_mul Q (weight c) (weight d)),
    eqToHom_trans, eqToHom_trans]

omit [MonoidalPreadditive C] [Fintype I] in
@[reassoc]
private theorem cast_mul_left {a b : ℕ} (h : a = b) (c : ℕ) :
    eqToHom (congrArg (B) h) ▷ B c ≫ μ b c =
      μ a c ≫ eqToHom (congrArg (B) (congrArg (· + c) h)) := by
  subst b
  simp

omit [MonoidalPreadditive C] [Fintype I] in
@[reassoc]
private theorem cast_mul_right {a b : ℕ} (h : a = b) (c : ℕ) :
    B c ◁ eqToHom (congrArg (B) h) ≫ μ c b =
      μ c a ≫ eqToHom (congrArg (B) (congrArg (c + ·) h)) := by
  subst b
  simp

/-- Associativity with the transport identifying the two sums of contents. -/
theorem gradedMul_assoc (c d e : I → ℕ) :
    gradedMul F c d ▷ grade F e ≫ gradedMul F (c+d) e ≫
      eqToHom (congrArg (grade F) (add_assoc c d e)) =
      (α_ _ _ _).hom ≫ grade F c ◁ gradedMul F d e ≫ gradedMul F c (d+e) := by
  apply (cancel_mono (includeGrade F (c+(d+e)))).mp
  simp only [Category.assoc, includeGrade_cast F (add_assoc c d e), gradedMul_includeGrade,
    gradedMul_includeGrade_assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  rw [← Category.assoc (includeGrade F c ⊗ₘ includeGrade F d),
    ← Category.assoc (includeGrade F d ⊗ₘ includeGrade F e),
    ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    cast_mul_left_assoc F (weight_add c d).symm, cast_mul_right_assoc F (weight_add d e).symm,
    ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_naturality_assoc, ← reassoc_of% (BraidCoinvariants.mul_assoc Q
      (weight c) (weight d) (weight e))]
  simp only [eqToHom_trans]

omit [RigidCategory C] in
theorem projector_zero : projector F 0 0 = 𝟙 (B 0) := by
  apply toQuotient_ext
  intro w
  have hz : content w = 0 := by funext i; simp [content]
  rw [toQuotient_projector, ite_eq_left hz, Category.comp_id]

/-- The homogeneous unit has content zero. -/
def gradedUnit : 𝟙_ C ⟶ grade F 0 :=
  π 0 ≫ toPiece F 0 0 ≫ eqToHom (congrArg (fun t => piece F t 0) weight_zero.symm)

omit [RigidCategory C] in
theorem gradedUnit_includeGrade :
    gradedUnit F ≫ includeGrade F 0 = π 0 ≫ eqToHom (congrArg (B) (weight_zero (I := I)).symm) := by
  rw [gradedUnit, includeGrade, Category.assoc, Category.assoc,
    cast_piece F _ (weight_zero (I := I)).symm, toPiece, fromPiece, image.fac_assoc,
    projector_zero, Category.id_comp]

theorem gradedUnit_mul (c : I → ℕ) :
    gradedUnit F ▷ grade F c ≫ gradedMul F 0 c ≫ eqToHom (congrArg (grade F) (zero_add c)) =
      (λ_ _).hom := by
  apply (cancel_mono (includeGrade F c)).mp
  rw [Category.assoc, Category.assoc, includeGrade_cast F (zero_add c),
    gradedMul_includeGrade_assoc, whiskerRight_comp_tensorHom_assoc, gradedUnit_includeGrade,
    ← tensorHom_comp_whiskerRight_assoc, cast_mul_left_assoc F (weight_zero (I := I)).symm,
    eqToHom_trans, eqToHom_trans, tensorHom_def', Category.assoc]
  erw [BraidCoinvariants.unit_mul, leftUnitor_naturality]

theorem gradedMul_unit (c : I → ℕ) :
    grade F c ◁ gradedUnit F ≫ gradedMul F c 0 ≫ eqToHom (congrArg (grade F) (add_zero c)) =
      (ρ_ _).hom := by
  apply (cancel_mono (includeGrade F c)).mp
  rw [Category.assoc, Category.assoc, includeGrade_cast F (add_zero c),
    gradedMul_includeGrade_assoc, whiskerLeft_comp_tensorHom_assoc, gradedUnit_includeGrade,
    ← tensorHom_comp_whiskerLeft_assoc, cast_mul_right_assoc F (weight_zero (I := I)).symm,
    eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.comp_id, tensorHom_def, Category.assoc,
    BraidCoinvariants.mul_unit, rightUnitor_naturality]

end CatLib.Frobenius.ColoredBraid
