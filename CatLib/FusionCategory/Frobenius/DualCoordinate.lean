/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:46:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordLattice

/-! # Norms of dual coordinates

Test the representative of a coordinate functional in the reverse
direction. This gives a fixed opposite row for each coordinate. The
rows can then be tensored before the test vector has been chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module
open scoped NNReal TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem basisSize.tmul (w : AbsoluteValue k ℝ≥0) (b : Basis ι k V) (c : Basis κ k W)
    (f : V) (g : W) :
    basisSize w (b.tensorProduct c) (f ⊗ₜ[k] g) ≤ basisSize w b f * basisSize w c g := by
  apply Finset.sup_le
  rintro ⟨i,j⟩ _
  rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm, map_mul]
  exact mul_le_mul' (coord w b f i) (coord w c g j)

theorem basisSize.basis_le (w : AbsoluteValue k ℝ≥0) (b : Basis ι k V) (i : ι) :
    basisSize w b (b i) ≤ 1 := by
  apply Finset.sup_le
  intro j _
  rw [Basis.repr_self_apply]
  split <;> simp

namespace FusionTree.WordLattice
variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    [IsAlgClosed k] [FusionCategory k C] {p : PivotalStructure C} {δ : k}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0} (h : WordLattice p δ ar w l)

include h in
theorem dual_coordinate (x y : FusionTree I) (i : Fin (d (x,y))) :
    ∃ g : y.obj L ⟶ x.obj L, l.sizes w y x g ≤ (w δ)⁻¹ ∧
      ∀ f, comparisonTrace k p.iso (x.obj L) (f ≫ g) = (l x y).repr f i := by
  obtain ⟨g,hg⟩ := BlockNorm.exists_trace_test p ((l x y).coord i)
  refine ⟨g,?_,hg⟩
  by_cases hz : g = 0
  · subst g
    simp [Lattice.sizes,basisSize]
  obtain ⟨f,hf,ht⟩ := h.test y x g hz
  rw [comparisonTrace_cyclic k p.iso g f, hg] at ht
  exact le_of_mul_le_mul_right
    (ht.trans (mul_le_mul_right (basisSize.coord w (l x y) f i) _)) hf

end FusionTree.WordLattice
end CatLib.Frobenius
