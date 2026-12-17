/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:31:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumTest
public import CatLib.FusionCategory.Frobenius.IntegralPresentation

/-! # Uniform simple frames under a fully faithful linear functor

Each image can be presented separately for the row estimate.
There is no monoidal compatibility condition on the presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
    {D : Type*} [Category* D] [FusionCategory k D]
    {p : PivotalStructure C} {q : PivotalStructure D}
    {w : AbsoluteValue k ℝ≥0} {δ : k} {d : FusionTree I × FusionTree I → ℕ}
    {a : Lattice k L d} {ar : S → Arrow L}

namespace SumFrame
variable (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (x : ∀ X, SumFrame L (F.obj X))
    (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)
    (ht : ∀ {X} (f : X ⟶ X), comparisonTrace k p.iso (F.obj X) (F.map f) =
      comparisonTrace k q.iso X f)

def pull (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) {X Y : D} (f : X ⟶ Y) :=
  norm (x X) (x Y) a w (F.map f)

omit [F.Additive] [F.Full] [F.Faithful] in
theorem pull_scalar (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) {X Y : D} (c : k) (f : X ⟶ Y) :
    pull F x a w (c • f) = w c * pull F x a w f := by
  rw [pull,pull,F.map_smul,scalar]

theorem pull_orth (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (X Y : D) :
    ∃ n, ∃ b : Basis (Fin n) k (X ⟶ Y), ∀ f, pull F x a w f = basisSize w b f := by
  obtain ⟨n,b,hb⟩ := orth (x X) (x Y) a w
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := Y))
    ⟨F.map_injective,F.map_surjective⟩
  refine ⟨n,b.map e.symm,fun f => ?_⟩
  change norm (x X) (x Y) a w (e f) = _
  rw [hb]
  simp only [basisSize,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm]

include h ht in
omit [F.Linear k] in
theorem pull_test {X Y : D} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, 0 < pull F x a w g ∧
      pull F x a w f * pull F x a w g ≤ (w δ)⁻¹ * w (comparisonTrace k q.iso X (f ≫ g)) := by
  have hn : F.map f ≠ 0 := fun e => hf (F.map_injective (e.trans (F.map_zero X Y).symm))
  obtain ⟨g,hg,hfg⟩ := test (x X) (x Y) h _ hn
  obtain ⟨u,rfl⟩ := F.map_surjective g
  refine ⟨u,hg,?_⟩
  rw [← ht,F.map_comp]
  exact hfg

include h hw ht in
theorem pull_frames [IsAlgClosed k] [Fintype (SimpleClass D)] :
    ∃ t : ∀ X : D, BlockFrame SimpleClass.rep X,
      (∀ X i, pull F x a w ((t X).ι i) ≤ 1) ∧
      ∀ X i, pull F x a w ((t X).π i) ≤ (w δ)⁻¹ :=
  BlockFrame.exists_bounded q w (fun {_ _} f => pull F x a w f) _ (pull_test F x h ht) hw
    (fun X i => pull_orth F x a w i.rep X)

end SumFrame
end CatLib.Frobenius.FusionTree
