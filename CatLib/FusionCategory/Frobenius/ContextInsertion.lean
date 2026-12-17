/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:31:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContextBases
public import CatLib.FusionCategory.Frobenius.MiddleDefect

/-! # Cup insertion and contraction between successive stages

At the restricted middle slot the insertion is the restriction of a
good word map. The next collapse starts with exactly the pullback
scalar, so an arbitrary outer context can use the same comparison.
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

def middleSize (n : ℕ) (j : SimpleClass C)
    (y : j.rep ⟶ F.obj ((P ⊗ (Pᘁ : C)) ⊗ slots (T q) n)) :=
  c.size _ j (y ≫ F.map ((P ⊗ (Pᘁ : C)) ◁ repeatMap (embed q) n))

theorem middle_laws [Epi q] (hn : 𝟙 B ≠ 0) (hp : Word P) (n : ℕ) (j : SimpleClass C) :
    UltrametricNormLaws w (c.middleSize q n j) := by
  let X := P ⊗ (Pᘁ : C)
  have hx := s.tensor hp (s.dual hp)
  have h := c.laws (s.tensor hx (actionWord_mem s hx s.unit n)) j
  let i := repeatMap (embed q) n
  let : IsSplitMono i := (WordCoordinates.middle_splits (k := k) q hn n).1
  let : IsSplitMono (X ◁ i) :=
    IsSplitMono.mk' ⟨X ◁ retraction i, by rw [← whiskerLeft_comp, IsSplitMono.id, whiskerLeft_id]⟩
  unfold middleSize
  constructor
  · exact fun x hx => h.pos _ fun he => hx
      ((cancel_mono (F.map (X ◁ i))).mp (by rw [zero_comp]; exact he))
  · intro a x
    rw [Linear.smul_comp, h.scalar]
  · intro x y
    rw [Preadditive.add_comp]
    exact h.add _ _

def tailMap (F : C ⥤ C) (n : ℕ) (j : SimpleClass C) :=
  Linear.rightComp k j.rep (F.map ((λ_ (slots (T q) n)).hom ≫ collapse (ScalarLift.scalar q) n))

namespace Stages

variable {c q} (a : c.Stages q) (n : ℕ) (j : SimpleClass C)

theorem insert (hp : Word P) (x : j.rep ⟶ F.obj (𝟙_ C)) :
    ∃ z, tailMap (k := k) q F n j z = x ∧
      c.middleSize q n j (z ≫ F.map (η_ P (Pᘁ) ▷ slots (T q) n)) ≤
        coordSupNorm (realAbv w) (a.basis n j) x := by
  obtain ⟨y, rfl, hy⟩ := a.lift n j x
  refine ⟨y ≫ F.map (λ_ (slots (T q) n)).inv, ?_, le_trans ?_ hy⟩
  · change (_ ≫ _) ≫ F.map _ = _
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc]
    rfl
  have hx := s.tensor hp (s.dual hp)
  have hu := actionWord_mem s hx s.unit n
  unfold middleSize slotSize
  rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, ← whisker_exchange,
    ← Category.assoc (λ_ _).inv, ← leftUnitor_inv_naturality, Category.assoc, F.map_comp,
    ← Category.assoc]
  apply (c.bound hu (s.tensor hx hu) _ j _).trans
  apply mul_le_of_le_one_right bot_le
  apply t.norm_good
  apply s.comp (t.leftInv hu)
  rw [← tensorHom_id]
  exact s.prod (t.cup hp) (s.id hu)

theorem contract (y : j.rep ⟶ F.obj (T q ⊗ slots (T q) n)) :
    coordSupNorm (realAbv w) (a.basis (n+1) j)
      (tailMap (k := k) q F n j (y ≫ F.map (ScalarLift.scalar q ▷ slots (T q) n))) ≤
        c.middleSize q n j (y ≫ F.map (embed q ▷ slots (T q) n)) := by
  have h := a.bound (n+1) j y
  unfold finish slotSize at h
  rw [collapse_succ, repeatMap, tensorHom_def] at h
  unfold middleSize
  change coordSupNorm _ _ ((_ ≫ _) ≫ F.map _) ≤ _
  rwa [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]

end Stages
end CatLib.Frobenius.WordCoordinates.Context
