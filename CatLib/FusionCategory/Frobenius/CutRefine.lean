/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:46:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutFamily

/-! # A uniform refinement across all unfiltered words

At each member of a finite family the same three tensor pieces
realize the full improvement in determinant difference. No division
by the dimension of a possibly zero piece is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut.Family
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {c : TensorCut C} {P B S M D : C} {z : Family Word} {l : ℝ}

def defect (q : P ⟶ B) [IsSplitEpi q] (u : S ⟶ M)
    {a : t.Context (c.surround P M).F} {b : z.Pairs k (c.surround P M)}
    (h : z.Valid a b) (i : z.I) (j : SimpleClass C) : ℝ :=
  (FiltrationSquare.ofSubmodules (realAbv w) (realAbv_nonarchimedean t.norm_nonarchimedean)
    (b i j).fst (b i j).snd _ _ (c.splits _ _ j
      (realAbv_nonarchimedean t.norm_nonarchimedean) q u (b i j) (h i j).split)).theta

theorem Upper.three (ih : z.Upper t l) (hs : Scales k c)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (q : P ⟶ B) [IsSplitEpi q] (u : S ⟶ M) [IsSplitMono u]
    {a : t.Context (c.surround P M).F} {b : z.Pairs k (c.surround P M)}
    (h : z.Valid a b) :
    z.cost (realAbv w) l b + z.total k (defect (c := c) q u h) ≤ 0 := by
  obtain ⟨K,i,hi,he⟩ := from_epi q
  obtain ⟨N,r,hp,hq⟩ := from_mono u
  obtain ⟨a₁,d,hd,pd⟩ := h.quotient hc hr q (𝟙 M)
  obtain ⟨e,he',pe⟩ := h.restrict i u
  obtain ⟨a₂,f,hf,pf⟩ := h.quotient hc hr (𝟙 P) r
  obtain ⟨g,hg,pg⟩ := hf.restrict i (𝟙 N)
  have h₁ := ih _ (hs.surround B M) a₁ d hd
  have h₂ := ih _ (hs.surround K S) _ e he'
  have h₃ := ih _ (hs.surround K N) _ g hg
  refine le_trans ?_ (add_nonpos (add_nonpos h₁ h₂) h₃)
  unfold cost
  rw [← total_add, ← total_add, ← total_add]
  apply total_mono
  intro x j
  have hv := realAbv_nonarchimedean t.norm_nonarchimedean
  exact (BasisPair.three hv l (c.splits _ _ j hv q u (b x j) (h x j).split)
    (pd x j) rfl (pf x j) (c.right_exact (k := k) _ _ j P hq).symm
    (pe x j) (c.move_injective _ _ _ _ _) (c.meet _ _ j he)
    (pg x j) (c.move_injective _ _ _ _ _) (c.image_quotient _ _ j he)).le

/-- First restrict the extra power on the right. The complementary
quotient only needs the unimproved inductive bound. -/
theorem Upper.refine (ih : z.Upper t l) (hs : Scales k c)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (q : P ⟶ B) [IsSplitEpi q] (u : S ⟶ M) [IsSplitMono u]
    (v : M ⟶ D) [IsSplitMono v]
    {a : t.Context (c.surround P D).F} {b : z.Pairs k (c.surround P D)}
    (h : z.Valid a b) :
    ∃ d : z.Pairs k (c.surround P M),
      ∃ hd : z.Valid (TensorCut.restrict (c := c) a (𝟙 P) v) d,
        z.cost (realAbv w) l b + z.total k (defect (c := c) q u hd) ≤ 0 := by
  obtain ⟨N,r,hp,hq⟩ := from_mono v
  obtain ⟨a₁,f,hf,pf⟩ := h.quotient hc hr (𝟙 P) r
  obtain ⟨d,hd,pd⟩ := h.restrict (𝟙 P) v
  have h₁ := ih _ (hs.surround P N) a₁ f hf
  have h₂ := ih.three hs hc hr q u hd
  refine ⟨d,hd,?_⟩
  have he : z.cost (realAbv w) l b = z.cost (realAbv w) l d + z.cost (realAbv w) l f := by
    unfold cost
    rw [← total_add]
    apply congrArg (z.total k)
    funext x j
    exact BasisPair.two (realAbv_nonarchimedean t.norm_nonarchimedean) l
      (pf x j) (pd x j) (c.move_injective _ _ _ _ _) (c.right_exact (k := k) _ _ j P hq)
  rw [he, add_right_comm]
  exact add_nonpos h₂ h₁

end CatLib.Frobenius.TensorCut.Family
