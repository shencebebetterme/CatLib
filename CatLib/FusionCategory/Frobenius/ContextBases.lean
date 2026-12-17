/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:27:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContextContraction
import all CatLib.NumberTheory.UltrametricDeterminant

/-! # One determinant space for all the middle powers

First restrict to the repeated pullback and then divide out by the
kernel of the repeated contraction. Each quotient is on the unit
slot of the same outer context. The norm of a minimum lift controls
the determinant at the far endpoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates.Context
open CategoryTheory MonoidalCategory Limits Module ScalarLift
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {F : C ⥤ C} (c : t.Context F) {P B : C} (q : P ⟶ B)

abbrev UnitBasis (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (F : C ⥤ C) (j : SimpleClass C) :=
  Basis (Fin (finrank k (j.rep ⟶ F.obj (𝟙_ C)))) k (j.rep ⟶ F.obj (𝟙_ C))

def slotSize (n : ℕ) (j : SimpleClass C) (x : j.rep ⟶ F.obj (slots (T q) n)) :=
  c.size _ j (x ≫ F.map (repeatMap (embed q) n))

def finish (F : C ⥤ C) (n : ℕ) := F.map (collapse (ScalarLift.scalar q) n)

structure Stages where
  basis : ℕ → ∀ j, UnitBasis k F j
  bound : ∀ n (j : SimpleClass C) (x : j.rep ⟶ F.obj (slots (T q) n)),
    coordSupNorm (realAbv w) (basis n j) (x ≫ finish (k := k) q F n) ≤ c.slotSize q n j x
  lift : ∀ n (j : SimpleClass C) (x : j.rep ⟶ F.obj (𝟙_ C)),
    ∃ y, y ≫ finish (k := k) q F n = x ∧ c.slotSize q n j y ≤ coordSupNorm (realAbv w) (basis n j) x

theorem stages [Epi q] (hn : 𝟙 B ≠ 0) (hp : Word P)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w) : Nonempty (c.Stages q) := by
  have ex (n : ℕ) (j : SimpleClass C) :
      ∃ d : UnitBasis k F j, (∀ x, coordSupNorm (realAbv w) d (x ≫ finish (k := k) q F n) ≤
        c.slotSize q n j x) ∧ ∀ x, ∃ y, y ≫ finish (k := k) q F n = x ∧
          c.slotSize q n j y ≤ coordSupNorm (realAbv w) d x := by
    obtain ⟨hi, he⟩ := middle_splits (k := k) q hn n
    let : IsSplitMono (repeatMap (embed q) n) := hi
    let : IsSplitEpi (repeatMap (ScalarLift.scalar q) n) := he
    let : IsSplitEpi (finish (k := k) q F n) := by
      let b := F.map ((eraseUnits n).inv ≫ section_ (repeatMap (ScalarLift.scalar q) n))
      refine IsSplitEpi.mk' ⟨b, ?_⟩
      unfold b finish collapse
      rw [← F.map_comp, Category.assoc, ← Category.assoc (section_ _), IsSplitEpi.id,
        Category.id_comp, Iso.inv_hom_id, F.map_id]
    have onto : Function.Surjective (Linear.rightComp k j.rep (finish (k := k) q F n)) := by
      intro x
      exact ⟨x ≫ section_ (finish (k := k) q F n), by simp⟩
    have h := c.laws (actionWord_mem s (s.tensor hp (s.dual hp)) s.unit n) j
    have hq : UltrametricNormLaws w (c.slotSize q n j) := by
      unfold slotSize
      constructor
      · exact fun x hx => h.pos _ fun he => hx
          ((cancel_mono (F.map (repeatMap (embed q) n))).mp (by simpa using he))
      · intro a x
        rw [Linear.smul_comp, h.scalar]
      · intro x y
        rw [Preadditive.add_comp]
        exact h.add _ _
    exact hq.quotient_basis hc (fun _ => hr _) _ onto
  choose d hd hl using ex
  exact ⟨d, hd, hl⟩

namespace Stages

variable {c q} (a : c.Stages q)

theorem zero (j : SimpleClass C) (x : j.rep ⟶ F.obj (𝟙_ C)) :
    coordSupNorm (realAbv w) (a.basis 0 j) x ≤ c.size _ j x := by
  have hh : finish (k := k) q F 0 = 𝟙 (F.obj (𝟙_ C)) := by
    change F.map (𝟙 _ ≫ 𝟙 (𝟙_ C)) = _
    rw [Category.id_comp, F.map_id]
  have h := a.bound 0 j x
  change coordSupNorm _ _ (x ≫ finish (k := k) q F 0) ≤ c.size (𝟙_ C) j (x ≫ F.map (𝟙 (𝟙_ C))) at h
  rwa [hh, F.map_id, Category.comp_id] at h

theorem compare {d : ℝ≥0} (h : t.Gain d (embed q) (ScalarLift.scalar q))
    (hp : Word P) (n : ℕ) (r : slots (P ⊗ (Pᘁ : C)) n ⟶ slots (T q) n)
    (he : repeatMap (embed q) n ≫ r = 𝟙 _)
    (hr : t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18)
    (j : SimpleClass C) (x : j.rep ⟶ F.obj (𝟙_ C)) :
    d ^ n * coordSupNorm (realAbv w) (a.basis 0 j) x ≤
      t.K ^ 18 * coordSupNorm (realAbv w) (a.basis n j) x := by
  obtain ⟨y, rfl, hy⟩ := a.lift n j x
  exact (mul_le_mul_right (a.zero j _) _).trans
    ((c.collapse_bound h hp n r he hr j y).trans (mul_le_mul_right hy _))

end Stages
end CatLib.Frobenius.WordCoordinates.Context
