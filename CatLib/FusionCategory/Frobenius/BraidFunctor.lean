/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:04:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskMap
public import CatLib.FusionCategory.Frobenius.BraidPadding

/-! # Tensor powers and the action of disk braids under a braided functor

The power starts with the tensor unit. The tensorators at all the
intermediate powers are part of the intertwiner.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] (X : C)

/-- Comparison for the parenthesization used in the Artin action. -/
def mapPowerIso : (n : ℕ) → word (F.obj X) n ≅ F.obj (word X n)
  | 0 => Functor.Monoidal.εIso F
  | n+1 => combine (mapPowerIso n) (Iso.refl _)

theorem map_crossing_square (n i : ℕ) (hi : i + 1 < n) :
    Square (mapPowerIso F X n) (mapPowerIso F X n)
      (crossing X (𝟙_ C) n i).hom (crossing (F.obj X) (𝟙_ D) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let a := mapPowerIso F X n
        let b : F.obj X ≅ F.obj X := Iso.refl _
        have ha := associate a b b
        have hb := (identity a).tensor (swap b b)
        have hc := ha.symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)
        simp only [id_tensorHom] at hb
        exact ha.comp (hb.comp hc)
    | succ i =>
      have h := (ih i (by omega)).tensor (identity (F := F) (A := X) (Iso.refl _))
      simp only [tensorHom_id] at h
      exact h

/-- All positive and negative crossings commute with comparison. -/
theorem move_square {n : ℕ} (b : GroupOn n) :
    Square (mapPowerIso F X n) (mapPowerIso F X n) (move X b) (move (F.obj X) b) := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    unfold move
    rw [action_generator, action_generator]
    exact map_crossing_square F X n i (by omega)
  | one => simpa [move] using identity (mapPowerIso F X n)
  | mul a b _ _ ha hb =>
    unfold move at *
    rw [map_mul, map_mul, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom]
    exact hb.comp ha
  | inv a _ ha =>
    exact ha.symm (by simp [move]) (by simp [move])

end CatLib.Frobenius.DiskMap
