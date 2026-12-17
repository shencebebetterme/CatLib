/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:22:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumNorm

/-! # The reverse trace inequality for finite sums of words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z U : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame
variable (x : SumFrame L X) (y : SumFrame L Y) (z : SumFrame L Z) (u : SumFrame L U)
    (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)

theorem single (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (i j)
    (f : (x.label i).obj L ⟶ (y.label j).obj L) :
    norm x y a w (x.π i ≫ f ≫ y.ι j) = a.sizes w (x.label i) (y.label j) f := by
  have he : x.entry y (x.π i ≫ f ≫ y.ι j) i j = f := by
    simp only [BlockFrame.entry,Category.assoc,y.diag,Category.comp_id]
    rw [← Category.assoc,x.diag,Category.id_comp]
  apply le_antisymm
  · rw [norm_le_iff]
    intro u v
    by_cases hi : u = i
    · subst u
      by_cases hj : j = v
      · subst v
        rw [he]
      simp [BlockFrame.entry,y.off j v hj,Lattice.sizes,basisSize]
    simp only [BlockFrame.entry,Category.assoc]
    rw [← Category.assoc,x.off u i hi,zero_comp]
    simp [Lattice.sizes,basisSize]
  · simpa only [he] using entry_le x y a w (x.π i ≫ f ≫ y.ι j) i j

theorem maximum (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ i j, norm x y a w f = a.sizes w (x.label i) (y.label j) (x.entry y f i j) := by
  obtain ⟨⟨i,j,t⟩,e⟩ := basisSize.maximum w (basis x y a) f hf
  refine ⟨i,j,le_antisymm ?_ (entry_le x y a w f i j)⟩
  rw [norm,e,basis,Basis.ofEquivFun_repr_apply]
  exact basisSize.coord w (a (x.label i) (y.label j)) (x.entry y f i j) t

include h in
theorem test (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, 0 < norm y x a w g ∧
      norm x y a w f * norm y x a w g ≤ (w δ)⁻¹ * w (comparisonTrace k p.iso X (f ≫ g)) := by
  obtain ⟨i,j,e⟩ := maximum x y a w f hf
  have hn : x.entry y f i j ≠ 0 := by
    intro he
    have hp := pos x y a w f hf
    rw [e,he] at hp
    simp [Lattice.sizes,basisSize] at hp
  obtain ⟨g,hg,hfg⟩ := h.test _ _ _ hn
  refine ⟨y.π j ≫ g ≫ x.ι i,?_⟩
  rw [single,e]
  refine ⟨hg,?_⟩
  rw [← Category.assoc,← Category.assoc,comparisonTrace_cyclic]
  simpa only [BlockFrame.entry,Category.assoc] using hfg

theorem orth (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) :
    ∃ n, ∃ b : Basis (Fin n) k (X ⟶ Y), ∀ f, norm x y a w f = basisSize w b f := by
  let e := Fintype.equivFin (Coord x y d)
  refine ⟨_,(basis x y a).reindex e,fun f => ?_⟩
  simp only [norm,basisSize,Basis.repr_reindex_apply]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have hi := basisSize.coord w ((basis x y a).reindex e) f (e i)
    simpa only [basisSize,Basis.repr_reindex_apply,e.symm_apply_apply] using hi
  · exact Finset.sup_le fun i _ => basisSize.coord w (basis x y a) f (e.symm i)

end SumFrame
end CatLib.Frobenius.FusionTree
