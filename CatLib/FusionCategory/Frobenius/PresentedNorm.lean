/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:28:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedFusion
public import CatLib.FusionCategory.Frobenius.SumTest
public import CatLib.FusionCategory.Frobenius.IntegralPresentation

/-! # The source norm on the category of specified words and sums -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
open scoped MonoidalCategory
namespace Presentations
variable (P : Presentations k L)
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}
    (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w a)

def size (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) {X Y : Obj P} (f : X ⟶ Y) :=
  SumFrame.norm (layout P X) (layout P Y) a w ((eval P).map f)

theorem orth (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (X Y : Obj P) :
    ∃ n, ∃ b : Basis (Fin n) k (X ⟶ Y), ∀ f, size P a w f = basisSize w b f := by
  obtain ⟨n,b,hb⟩ := SumFrame.orth (layout P X) (layout P Y) a w
  let e : (X ⟶ Y) ≃ₗ[k] ((eval P).obj X ⟶ (eval P).obj Y) :=
    InducedCategory.homLinearEquiv
  refine ⟨n,b.map e.symm,fun f => ?_⟩
  change SumFrame.norm _ _ a w (e f) = _
  rw [hb]
  simp only [basisSize,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm]

def sourceNorm : SourceNorm (pivot P p) w where
  r {_ _} f := size P a w f
  scalar c f := SumFrame.scalar _ _ a w c ((eval P).map f)
  id_le X := SumFrame.identity (layout P X) h
  comp_le f g := SumFrame.comp _ _ _ h hw ((eval P).map f) ((eval P).map g)
  tensor_le f g := SumFrame.tensor_le _ _ _ _ h ((eval P).map f) ((eval P).map g)
  K := (w δ)⁻¹
  one_le := (one_le_inv₀ (w.pos hδ)).mpr hd
  test {X Y} f hf := by
    have hn : (eval P).map f ≠ 0 := fun e => hf
      ((eval P).map_injective (e.trans ((eval P).map_zero X Y).symm))
    obtain ⟨g,hg,ht⟩ := SumFrame.test (layout P X) (layout P Y) h _ hn
    refine ⟨InducedCategory.homMk g,hg,?_⟩
    rw [trace]
    exact ht
  orth X i := orth P a w i.rep X

end Presentations
end CatLib.Frobenius.FusionTree
