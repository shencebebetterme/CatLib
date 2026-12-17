/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:49:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutRestore

/-! # The middle estimate with the actual induced norms

Under the slide isometry the norm restricted to the pullback power
is exactly the norm used for insertion. The two subspace identities
then transfer the determinant bound from that insertion to the defect
of the original tensor cut.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module WordCoordinates ScalarLift
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {c : TensorCut C} {X Y P B : C} (a : t.Context c.F)
    (q : P ⟶ B) (hp : Word P) (n : ℕ)

def sectionWord (P : C) (n : ℕ) := (Pᘁ : C) ⊗ slots (P ⊗ (Pᘁ : C)) n

theorem section_mem (s : WordMoves Word) (hp : Word P) (n : ℕ) :
    Word (sectionWord (k := k) P n) :=
  s.tensor (s.dual hp) (actionWord_mem s (s.tensor hp (s.dual hp)) s.unit n)

def subPower := (Pᘁ : C) ◁ repeatMap (embed q) n

def dualMap := (qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)) ▷ slots (T q) n

theorem subPower_mono [Epi q] (hn : 𝟙 B ≠ 0) : IsSplitMono (subPower (k := k) q n) := by
  let i := repeatMap (embed q) n
  let : IsSplitMono i := (WordCoordinates.middle_splits (k := k) q hn n).1
  refine IsSplitMono.mk' ⟨(Pᘁ : C) ◁ retraction i, ?_⟩
  unfold subPower
  rw [← whiskerLeft_comp, IsSplitMono.id, whiskerLeft_id]

theorem dualMap_mono [IsSplitEpi q] : IsSplitMono (dualMap (k := k) q n) := by
  refine IsSplitMono.mk' ⟨((section_ q)ᘁ : (Pᘁ : C) ⟶ (Bᘁ : C)) ▷ slots (T q) n, ?_⟩
  unfold dualMap
  rw [← comp_whiskerRight, ← comp_rightAdjointMate, IsSplitEpi.id, rightAdjointMate_id,
    id_whiskerRight]

variable [IsSplitEpi q] [IsSplitMono (subPower (k := k) q n)]

def onPower : t.Context (c.surround P ((Pᘁ : C) ⊗ slots (T q) n)).F :=
  TensorCut.restrict (c := c) (inner (c := c) a hp (section_mem (k := k) s hp n)) (𝟙 P) (subPower (k := k) q n)

variable (hz : Word (X ⊗ Y)) (e : HalfBraiding (X ⊗ Y))
    (he : ∀ {M}, Word M → s.good (e.β M).hom ∧ s.good (e.β M).inv)
    (j : SimpleClass C)
    {b : Pair k (c.surround P ((Pᘁ : C) ⊗ slots (T q) n)) X Y j}
    (h : Fits (onPower (c := c) a q hp n) b)

omit [IsSplitEpi q] in
include h he in
theorem restore_norm
    (x : j.rep ⟶ (c.shifted X Y (slots (T q) n)).obj (P ⊗ (Pᘁ : C))) :
    coordSupNorm (realAbv w) b.fst
      (c.restore (k := k) X Y j e P (Pᘁ : C) (slots (T q) n) x) =
        (tail a hz).middleSize q n j x := by
  rw [h.actual]
  have ht := c.restore_nat X Y j e (𝟙 P) (𝟙 (Pᘁ : C)) (repeatMap (embed q) n) x
  rw [id_tensorHom_id, id_tensorHom, id_tensorHom] at ht
  change a.size _ j (c.move (k := k) X Y j (𝟙 P) (subPower (k := k) q n)
    (c.restore (k := k) X Y j e P (Pᘁ : C) (slots (T q) n) x)) = _
  unfold subPower
  erw [← ht]
  exact slide_isometry a e hz he hp (s.dual hp) (actionWord_mem s
    (s.tensor hp (s.dual hp)) s.unit n) j _

include he in
theorem step_loss (hn : 𝟙 P ≠ 0) (d : (tail a hz).Stages q)
    (hs : SplitsSum (realAbv w) b.snd (c.killed (k := k) X Y j q ((Pᘁ : C) ⊗ slots (T q) n))
      (c.image (k := k) X Y j P (dualMap (k := k) q n))) (hb : Fits (onPower (c := c) a q hp n) b) :
    detValue (realAbv w) (d.basis n j) (d.basis (n+1) j) ≤
      (FiltrationSquare.ofSubmodules (realAbv w) (realAbv_nonarchimedean t.norm_nonarchimedean)
        b.fst b.snd _ _ hs).theta := by
  have hv := realAbv_nonarchimedean t.norm_nonarchimedean
  have hi := (c.restore_bijective (k := k) X Y j e P (Pᘁ : C) (slots (T q) n)).1
  obtain ⟨r,hr⟩ := b.exists_restriction _ hv _ hi
  have ha := c.restore_killed X Y j e q (slots (T q) n)
  have hg := c.restore_image X Y j e q (slots (T q) n)
  refine le_trans ?_ (hr.defect hv hi ha hg hs).le
  refine d.loss (c.adj.comp (tensorRightAdjunction (ᘁ(X ⊗ Y)) (X ⊗ Y))) hp hn n j
    r.fst r.snd ?_ _
  exact fun x => (hr.1 x).trans (restore_norm (c := c) a q hp n hz e he j hb x)

end CatLib.Frobenius.TensorCut
