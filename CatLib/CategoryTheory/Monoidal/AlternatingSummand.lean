/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.AlternatingPower
public import CatLib.CategoryTheory.Abelian.FiniteSumSplit

/-! # Alternating powers detect a complementary summand

An alternating sum on n+1 slots restricts to the one on n slots
after inserting and projecting out a distinguished copy of the unit.
All other insertions pair that projection with the complementary
summand and vanish. No semisimplicity or trace on the target is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingPower
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] {X Y : C}

local notation "U" => 𝟙_ C

private theorem swap_zero {A B : C} (a : A ⟶ B) (f : Y ⟶ X)
    (u : (U) ⟶ X) (v : X ⟶ (U)) (zero : f ≫ v = 0) (t : B ⊗ X ⟶ B ⊗ X) :
    ((a ⊗ₘ f) ⊗ₘ u) ≫ rightSwap X B ≫ t ▷ X ≫ (B ⊗ X) ◁ v = 0 := by
  rw [← whisker_exchange, rightSwap, Category.assoc, Category.assoc,
    ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← braiding_naturality_left, whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
    tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft, zero]
  simp [tensorHom_def]

theorem insert_last (f : Y ⟶ X) (u : (U) ⟶ X) (v : X ⟶ (U))
    (zero : f ≫ v = 0) (one : u ≫ v = 𝟙 _) (n : ℕ) :
    (map f n ⊗ₘ u) ≫ ins X n ≫ obj X n ◁ v = map f n ▷ (U) := by
  cases n with
  | zero =>
    erw [ins, InvolutiveCrossing.insert, Category.id_comp, tensorHom_comp_whiskerLeft, one,
      tensorHom_id]
  | succ n =>
    erw [ins, InvolutiveCrossing.insert, Preadditive.add_comp, Category.id_comp,
      Preadditive.comp_add, tensorHom_comp_whiskerLeft, one, tensorHom_id]
    refine (congrArg₂ (· + ·) rfl ?_).trans (add_zero _)
    change ((map f n ⊗ₘ f) ⊗ₘ u) ≫ ((-rightSwap X (obj X n)) ≫ ins X n ▷ X) ≫
      (obj X n ⊗ X) ◁ v = 0
    rw [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg, swap_zero _ _ _ _ zero, neg_zero]

/-- One copy of the unit lowers the alternating-power bound by one. -/
theorem lower (f : Y ⟶ X) (g : X ⟶ Y) (fg : f ≫ g = 𝟙 Y)
    (u : (U) ⟶ X) (v : X ⟶ (U)) (zero : f ≫ v = 0) (one : u ≫ v = 𝟙 _)
    (n : ℕ) (h : alt X (n+1) = 0) : alt Y n = 0 := by
  have eq : (map f n ⊗ₘ u) ≫ (alt X n ▷ X ≫ ins X n) ≫ obj X n ◁ v ≫ map g n ▷ (U) = 0 := by
    change (map f n ⊗ₘ u) ≫ alt X (n+1) ≫ _ = 0
    rw [h, zero_comp, comp_zero]
  rw [Category.assoc, tensorHom_comp_whiskerRight_assoc, ← natural, ← whiskerRight_comp_tensorHom,
    Category.assoc, ← Category.assoc (ins X n),
    ← Category.assoc (map f n ⊗ₘ u), insert_last f u v zero one,
    ← comp_whiskerRight, map_retract f g fg, id_whiskerRight,
    Category.comp_id] at eq
  apply (cancel_epi (ρ_ _).hom).mp
  rw [comp_zero, ← rightUnitor_naturality, eq, zero_comp]

theorem zero_of_alt_one (h : alt X 1 = 0) : IsZero X := by
  have id : 𝟙 ((U) ⊗ X) = 0 := by
    simpa [alt, InvolutiveCrossing.sum, InvolutiveCrossing.insert] using h
  exact ((IsZero.iff_id_eq_zero _).mpr id).of_iso (λ_ X).symm

variable [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- EGNO 9.10.10, in any additive symmetric tensor target. -/
theorem isZero_complement {N : C} {d : ℕ} (e : X ≅ (⨁ fun _ : Fin d => (U)) ⊞ N)
    (h : alt X (d+1) = 0) : IsZero N := by
  induction d generalizing X with
  | zero =>
    have z := zero_of_alt_one h
    rw [IsZero.iff_id_eq_zero]
    have a := z.of_iso e.symm
    rw [← biprod.inr_snd (X := ⨁ fun _ : Fin 0 => (U)), a.eq_of_tgt biprod.inr 0, zero_comp]
  | succ d ih =>
    let s : (⨁ fun _ : Fin (d+1) => (U)) ≅ (U) ⊞ (⨁ fun _ : Fin d => (U)) :=
      splitFinCopies (U) (show 1 ≤ d+1 by omega) ≪≫
        biprod.mapIso (biproductUniqueIso _) (Iso.refl _)
    let a := e ≪≫ biprod.mapIso s (Iso.refl N) ≪≫ biprod.associator _ _ _
    refine ih (Iso.refl _) (lower (biprod.inr ≫ a.inv) (a.hom ≫ biprod.snd) ?_
      (biprod.inl ≫ a.inv) (a.hom ≫ biprod.fst) ?_ ?_ _ h) <;> simp

end CatLib.AlternatingPower
