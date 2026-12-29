/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:20:49 +08:00
-/
module

public import CatLib.FusionCategory.Braid.TwoChannels
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing

/-!
# Comparing two-channel braidings

For a self-dual Schur object the cap followed by the cup is canonical.
Consequently a linear tensor functor carrying one such object to another
preserves their bracket expressions. Comparing the two coefficients detects
preservation of the self-crossing. Opposite coefficients give the negative
crossing equation, which is useful on even tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k]

/-- Independence of the cup-cap endomorphism from the chosen self-pairing. -/
theorem SelfPairing.cupCap_eq {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {X : C} (p q : ExactPairing X X)
    (scalar : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    p.evaluation' ≫ p.coevaluation' = q.evaluation' ≫ q.coevaluation' := by
  have a := rightDualIso_evaluation p q
  have b := rightDualIso_coevaluation p q
  obtain ⟨c,hc⟩ := scalar (rightDualIso p q).hom
  rw [← a, ← b, hc]
  simp

namespace ArtinBraid.Kauffman
variable {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    {X : C} {Y : D} [ExactPairing X X] [ExactPairing Y Y] {A B t : k}

variable [BraidedCategory C] in
/-- Changing the scalar action acts on the bracket parameter by the same automorphism. -/
theorem conjugate_bracket (σ : k ≃+* k)
    (h : (β_ X X).hom = A • 𝟙 _ + A⁻¹ • (ε_ X X ≫ η_ X X)) :
    letI := FusionCategory.conjugate (C := C) σ
    (β_ X X).hom = σ A • 𝟙 _ + (σ A)⁻¹ • (ε_ X X ≫ η_ X X) := by
  change (β_ X X).hom = σ.symm (σ A) • 𝟙 _ + σ.symm (σ A)⁻¹ • (ε_ X X ≫ η_ X X)
  rwa [map_inv₀, σ.symm_apply_apply]

variable [IsAlgClosed k] [Simple Y] (F : C ⥤ D) [F.Monoidal] (e : F.obj X ≅ Y)

/-- The cap followed by the cup commutes with every strong monoidal comparison
to a Schur object. -/
theorem map_cupCap :
    ((e.inv ⊗ₘ e.inv) ≫ μ F X X) ≫ F.map (ε_ X X ≫ η_ X X) =
      (ε_ Y Y ≫ η_ Y Y) ≫ (e.inv ⊗ₘ e.inv) ≫ μ F X X := by
  let := mapExactPairing F X X
  have a := SelfPairing.cupCap_eq (k := k) (exactPairingCongr e.symm e.symm)
    (inferInstance : ExactPairing Y Y) (fun f => ⟨endScalar k f, (HasScalarEnd.smul_id f).symm⟩)
  change (Y ◁ e.inv ≫ e.inv ▷ F.obj X ≫ μ F X X ≫ F.map (ε_ X X) ≫ η F) ≫
    (((ε F ≫ F.map (η_ X X) ≫ δ F X X) ≫ F.obj X ◁ e.hom) ≫ e.hom ▷ Y) =
      ε_ Y Y ≫ η_ Y Y at a
  rw [← a, F.map_comp]
  simp only [tensorHom_def',Category.assoc,Functor.Monoidal.η_ε_assoc,
    ← whisker_exchange_assoc e.hom e.inv, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, id_whiskerRight,
    Functor.Monoidal.δ_μ,Category.comp_id]

variable [BraidedCategory C] [BraidedCategory D] [F.Linear k] [F.Additive]
    (hX : (β_ X X).hom = A • 𝟙 _ + A⁻¹ • (ε_ X X ≫ η_ X X))
    (hY : (β_ Y Y).hom = B • 𝟙 _ + B⁻¹ • (ε_ Y Y ≫ η_ Y Y))

include hX in
omit [BraidedCategory D] in
theorem map_bracket :
    ((e.inv ⊗ₘ e.inv) ≫ μ F X X) ≫ F.map (β_ X X).hom =
      (A • 𝟙 _ + A⁻¹ • (ε_ Y Y ≫ η_ Y Y)) ≫ (e.inv ⊗ₘ e.inv) ≫ μ F X X := by
  rw [hX,F.map_add,F.map_smul,F.map_smul,F.map_id,Preadditive.comp_add,
    Linear.comp_smul, Linear.comp_smul, map_cupCap F e]
  simp

include e hX hY

private theorem crossing_iff :
    PreservesCrossing F X X ↔
      A • 𝟙 _ + A⁻¹ • (ε_ Y Y ≫ η_ Y Y) = B • 𝟙 _ + B⁻¹ • (ε_ Y Y ≫ η_ Y Y) := by
  unfold PreservesCrossing
  rw [← cancel_epi (e.inv ⊗ₘ e.inv), ← Category.assoc, map_bracket F e hX,
    braiding_naturality_assoc, hY, cancel_mono]

/-- Equal parameters suffice even without a restriction on the loop value. -/
theorem preservesCrossing_of_eq (h : A = B) : PreservesCrossing F X X := by
  rw [crossing_iff F e hX hY,h]

/-- Opposite bracket parameters contribute one minus sign per crossing. -/
theorem map_bracket_neg (h : A = -B) :
    μ F X X ≫ F.map (β_ X X).hom = -((β_ (F.obj X) (F.obj X)).hom ≫ μ F X X) := by
  rw [← cancel_epi (e.inv ⊗ₘ e.inv), ← Category.assoc, map_bracket F e hX,
    Preadditive.comp_neg, braiding_naturality_assoc, hY, h, inv_neg, neg_smul, neg_smul,
    ← neg_add, Preadditive.neg_comp]

/-- The bracket parameter is a complete test for preservation of this
self-crossing when the identity and cup-cap are linearly independent. -/
theorem preservesCrossing_iff (hloop : η_ Y Y ≫ ε_ Y Y = t • 𝟙 (𝟙_ D))
    (ht : t ^ 2 ≠ 1) : PreservesCrossing F X X ↔ A = B := by
  refine ⟨fun h => ?_,preservesCrossing_of_eq F e hX hY⟩
  have a := (crossing_iff F e hX hY).mp h
  have z : (A-B) • 𝟙 (Y ⊗ Y) + (A⁻¹-B⁻¹) • (ε_ Y Y ≫ η_ Y Y) = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,a,sub_self]
  have s := Fintype.linearIndependent_iff.mp (independent_cupCap hloop (id_nonzero Y) ht)
    ![A-B, A⁻¹-B⁻¹] (by simpa [Fin.sum_univ_two] using z) 0
  exact sub_eq_zero.mp s

end ArtinBraid.Kauffman
end CatLib
