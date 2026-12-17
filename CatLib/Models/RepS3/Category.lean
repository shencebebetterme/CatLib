/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionRing.RankThree.Tables
public import CatLib.Models.FiniteGroupRepresentations
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The representation category of S₃

The trivial, standard and sign representations give the three simples. Their
characters recover the regular character and compute every tensor multiplicity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped FiniteGroupRepresentations

namespace CatLib.RepS3

abbrev G := Equiv.Perm (Fin 3)

local instance : Fintype G := fintypePerm

/-- Matrices in the ordered basis e₀−e₂, e₁−e₂ of the standard representation. -/
def standard (g : G) : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  (if i.castSucc = g j.castSucc then 1 else 0) - (if i.castSucc = g 2 then 1 else 0)

def degree : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

/-- The three integral matrix actions. The sign is the determinant of the
standard action on the sum-zero plane. -/
def integralMatrix : (i : Fin 3) → G → Matrix (Fin (degree i)) (Fin (degree i)) ℤ
  | 0, _ => 1
  | 1, g => standard g
  | 2, g => !![(standard g 0 0)*(standard g 1 1)-(standard g 0 1)*(standard g 1 0)]

theorem action_one : ∀ i, integralMatrix i 1 = 1 := by decide

set_option maxRecDepth 4096 in
theorem action_mul : ∀ i g h, integralMatrix i (g*h) = integralMatrix i g * integralMatrix i h := by
  decide

/-- Complexify the integral matrices, then let them act on column vectors. -/
noncomputable def rep (i : Fin 3) : FDRep ℂ G :=
  let f : G →* Matrix (Fin (degree i)) (Fin (degree i)) ℤ :=
    { toFun := integralMatrix i, map_one' := action_one i, map_mul' := action_mul i }
  FDRep.of (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp f))

def chi (i : Fin 3) (g : G) : ℤ := (integralMatrix i g).trace

private theorem character (i : Fin 3) (g : G) : (rep i).character g = chi i g := by
  change LinearMap.trace ℂ _ (((integralMatrix i g).map (Int.castRingHom ℂ)).toLin') = _
  rw [Matrix.trace_toLin'_eq]
  simp [chi, Matrix.trace, Matrix.diag]

private theorem card_G : Nat.card G = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem norms : ∀ i, ∑ g : G, chi i g * chi i g⁻¹ = 6 := by decide

private theorem regular : ∀ g : G, chi 0 g + 2*chi 1 g + chi 2 g = if g = 1 then 6 else 0 := by
  decide

/-- The three matrix representations are irreducible by their character norms. -/
instance (i : Fin 3) : Simple (rep i) := by
  apply (FDRep.simple_iff_char_is_norm_one _).mpr
  simp only [character, card_G]
  exact_mod_cast norms i

private theorem distinct_chars : ∀ i j, (∀ g, chi i g = chi j g) → i = j := by decide

/-- A simple orthogonal to all three characters would be orthogonal to the regular
character. Evaluating its contribution at the identity contradicts positive dimension. -/
theorem surjective_classes : Function.Surjective (fun i : Fin 3 => SimpleClass.of (rep i)) := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by rw [card_G]; norm_num)
  intro V
  by_contra! h
  have orth (i : Fin 3) : ∑ g : G, (chi i g : ℂ) * V.rep.character g⁻¹ = 0 := by
    have ne : ¬ Nonempty (rep i ≅ V.rep) := by
      intro e
      exact h i ((SimpleClass.of_eq_iff.mpr e).trans V.of_rep)
    have eq := FDRep.char_orthonormal (rep i) V.rep
    simp only [character, card_G, ite_eq_right_iff.mpr (fun h => (ne h).elim)] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  have reg (g : G) : (chi 0 g : ℂ) + 2*(chi 1 g : ℂ) + (chi 2 g : ℂ) =
      if g = 1 then 6 else 0 := by
    split_ifs with e <;> exact_mod_cast (by simpa [e] using regular g :
      chi 0 g + 2*chi 1 g + chi 2 g = _)
  have sum : ∑ g : G, ((chi 0 g : ℂ) + 2*(chi 1 g : ℂ) + (chi 2 g : ℂ)) *
      V.rep.character g⁻¹ = 0 := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, orth,
      mul_zero, add_zero]
  have zero : Module.finrank ℂ V.rep = 0 := by
    simp [reg, ite_mul] at sum
    exact_mod_cast sum
  have pos : 0 < Module.finrank ℂ V.rep := by
    apply Module.finrank_pos_iff.mpr
    by_contra! hsub
    have h : 𝟙 V.rep = 0 := by
      ext x
      exact @Subsingleton.elim _ hsub _ _
    exact id_nonzero V.rep h
  omega

/-- Numbering all simple representations by the trivial, standard and sign characters. -/
noncomputable def numbering : Fin 3 ≃ SimpleClass (FDRep ℂ G) :=
  Equiv.ofBijective (fun i => SimpleClass.of (rep i)) ⟨by
    intro i j h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
    apply distinct_chars
    intro g
    exact_mod_cast (by simpa only [character] using congrFun (FDRep.char_iso e) g :
      (chi i g : ℂ) = chi j g), surjective_classes⟩

private theorem triple : ∀ i j k, ∑ g : G, (chi i g * chi j g) * chi k g⁻¹ =
    6 * (RankThree.selfDualTable 1 0 1 0 i j k : ℤ) := by decide

/-- All 27 Grothendieck structure constants of Rep(S₃) agree with K(1,0,1,0). -/
theorem category_table : categoryTable ℂ numbering = RankThree.selfDualTable 1 0 1 0 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by rw [card_G]; norm_num)
  funext i j k
  change fusionMultiplicity ℂ (SimpleClass.of (rep i)).rep (SimpleClass.of (rep j)).rep
    (SimpleClass.of (rep k)).rep = _
  rw [fusionMultiplicity_congr ℂ (SimpleClass.repOfIso _) (SimpleClass.repOfIso _)
    (SimpleClass.repOfIso _)]
  apply Nat.cast_injective (R := ℂ)
  change (Module.finrank ℂ (rep k ⟶ rep i ⊗ rep j) : ℂ) = _
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant, FDRep.char_tensor]
  simp only [Pi.mul_apply, character, card_G]
  have ht : ∑ g : G, ((chi i g : ℂ) * (chi j g : ℂ)) * (chi k g⁻¹ : ℂ) =
      6 * (RankThree.selfDualTable 1 0 1 0 i j k : ℂ) := by exact_mod_cast triple i j k
  rw [ht]
  ring

end CatLib.RepS3
