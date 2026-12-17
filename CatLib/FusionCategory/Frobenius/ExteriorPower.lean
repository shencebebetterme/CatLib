/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:43:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskMap
public import CatLib.FusionCategory.Frobenius.FullTwist
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # Braid actions on powers of a single exterior pair -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory ArtinBraid BraidPadding
open scoped CategoryTheory.Prod
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [Category* E] [MonoidalCategory E] [BraidedCategory E]
    (T : C × D ⥤ E) [T.Braided] (X : C) (Y : D) {n : ℕ}

local notation "Q" => T.obj (X,Y)

def powerIso : (n : ℕ) → word Q n ≅ T.obj (word X n,word Y n)
  | 0 => Functor.Monoidal.εIso T
  | n+1 => combine (powerIso n) (Iso.refl Q)

theorem crossing_square (n i : ℕ) (hi : i+1 < n) :
    Square (powerIso T X Y n) (powerIso T X Y n)
      ((crossing X (𝟙_ C) n i).hom ×ₘ (crossing Y (𝟙_ D) n i).hom)
      (crossing Q (𝟙_ E) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let e := powerIso T X Y n
        let a : Q ≅ T.obj (X,Y) := Iso.refl _
        have mid := (identity e).tensor (swap a a)
        rw [id_tensorHom,id_tensorHom] at mid
        exact (associate e a a).comp (mid.comp
          ((associate e a a).symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)))
    | succ i =>
      have h := (ih i (by omega)).tensor (identity (F := T) (A := (X,Y)) (Iso.refl Q))
      rw [tensorHom_id,tensorHom_id] at h
      exact h

theorem power_square (b : GroupOn n) :
    Square (powerIso T X Y n) (powerIso T X Y n) (move X b ×ₘ move Y b) (move Q b) := by
  have gen : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator,PresentedGroup.closure_range_of]; trivial
  induction gen using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    simp only [move,action_generator]
    exact crossing_square T X Y n i (by omega)
  | one =>
    simp only [move,map_one,Aut.one_asIso,Iso.refl_hom]
    exact identity _
  | mul b c _ _ hb hc =>
    rw [move_mul,move_mul,move_mul]
    exact hc.comp hb
  | inv b _ hb =>
    apply hb.symm
    · apply Prod.ext
      · change move X b ≫ move X b⁻¹ = 𝟙 _
        rw [← move_mul,inv_mul_cancel]
        simp [move]
      · change move Y b ≫ move Y b⁻¹ = 𝟙 _
        rw [← move_mul,inv_mul_cancel]
        simp [move]
    · rw [← move_mul,mul_inv_cancel]
      simp [move]

end CatLib.Frobenius.DiskMap
