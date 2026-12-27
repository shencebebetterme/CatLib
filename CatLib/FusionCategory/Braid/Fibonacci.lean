/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Deligne
public import CatLib.FusionCategory.ModularExtension.SixteenFold
public import CatLib.RepresentationTheory.TensorOrbit

/-! # The tensor of two Fibonacci anyons misses special unitaries

For the two Fibonacci charges and any braided Deligne presentation, the
multiplicity space of the output (unit, second charge) splits as a diagonal
tensor product. Its two factors have dimension at least two from four
strands on. This proves the obstruction to special unitary density in
the product case of the small-rank anyon question (R410).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits MonoidalCategory BraidPadding ArtinBraid Matrix Module
open scoped CategoryTheory.Prod
attribute [local instance] productBraiding Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    {X : C} {Y : D}

/-- The fusion rule gives the Fibonacci recursion on every multiplicity space. -/
theorem fibonacci_multiplicity (h : X ⊗ X ≅ (𝟙_ C) ⊞ X) (S : C) (n : ℕ) :
    finrank ℂ (S ⟶ word X (n + 2)) =
      finrank ℂ (S ⟶ word X n) + finrank ℂ (S ⟶ word X (n + 1)) := by
  let e : word X (n + 2) ≅ word X n ⊞ word X (n + 1) :=
    (α_ (word X n) X X) ≪≫ (word X n ◁ᵢ h) ≪≫
      (tensorLeft (word X n)).mapBiprod (𝟙_ C) X ≪≫ biprod.mapIso (ρ_ _) (Iso.refl _)
  rw [(Linear.homCongr ℂ (Iso.refl S) e).finrank_eq, TensorCategory.finrank_hom_biprod]

/-- Both Fibonacci sectors have multiplicity at least two from four strands on. -/
theorem two_le_fibonacci_multiplicity (h : X ⊗ X ≅ (𝟙_ C) ⊞ X) (S : C)
    (hs : Nonempty (S ≅ 𝟙_ C) ∨ Nonempty (S ≅ X)) [Simple S] {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ finrank ℂ (S ⟶ word X n) := by
  let a i := finrank ℂ (S ⟶ word X i)
  have recu (i) : a (i + 2) = a i + a (i + 1) := fibonacci_multiplicity h S i
  have init : 1 ≤ a 0 ∨ 1 ≤ a 1 := by
    have pos (i) (e : S ≅ word X i) : 1 ≤ a i :=
      Module.finrank_pos_iff.mpr ⟨e.hom, 0, fun eq => id_nonzero S
        (by rw [← e.hom_inv_id, eq, zero_comp])⟩
    rcases hs with e | e
    · exact Or.inl (pos 0 e.some)
    · exact Or.inr (pos 1 (e.some ≪≫ (λ_ X).symm))
  change 2 ≤ a n
  induction n, hn using Nat.le_induction with
  | base =>
    have h₀ : a 2 = a 0 + a 1 := recu 0
    have h₁ : a 3 = a 1 + a 2 := recu 1
    have h₂ : a 4 = a 2 + a 3 := recu 2
    omega
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    change 2 ≤ a (m + 1) at ih
    rw [recu]
    omega

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- In a braided product of Fibonacci factors, the diagonal charge misses
special unitaries in every basis of the indicated sector. -/
theorem fibonacci_product_not_dense {T : C × D ⥤ E} [T.Braided]
    (hT : TensorCategory.IsDeligneProduct ℂ T) (hX : X ⊗ X ≅ (𝟙_ C) ⊞ X)
    (hY : Y ⊗ Y ≅ (𝟙_ D) ⊞ Y) [Simple Y] {n : ℕ} (hn : 4 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (T.obj (𝟙_ C, Y) ⟶ word (T.obj (X,Y)) n)) :
    ∃ M ∈ specialUnitaryGroup ι ℂ,
      M ∉ closure (Set.range fun g => LinearMap.toMatrix b b
        (braidMultiplicityAction ℂ (T.obj (X,Y)) (T.obj (𝟙_ C,Y)) n g)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact exists_specialUnitary_notMem_closure_of_tprod
    (DiskMap.exteriorEquiv T X (𝟙_ C) Y Y n hT)
    (two_le_fibonacci_multiplicity hX _ (Or.inl ⟨Iso.refl _⟩) hn)
    (two_le_fibonacci_multiplicity hY _ (Or.inr ⟨Iso.refl _⟩) hn) b

end CatLib.Frobenius
