/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:48:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeGrowth

/-! # Tree vertices from integral column bases

Composition-dual rows differ from trace-dual rows by the simple
dimension. The scaled inverse trace tensor therefore bounds the row
of every basis column independently of the lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {X Y : C} {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

namespace TreeFrame

variable {k : Type*} [Field k] [IsAlgClosed k] [FusionCategory k C]
    {S : C} [Simple S] {J K : Type*} [Fintype J] [Fintype K]
    (b : Basis J k (S ⟶ X))

def projection (j : J) : X ⟶ S := (simplePairingEquiv k S X).symm (b.coord j)

omit [Fintype J] in
theorem col_projection (f : S ⟶ X) (j : J) :
    f ≫ projection b j = b.repr f j • 𝟙 S := by
  have h := LinearMap.congr_fun ((simplePairingEquiv k S X).apply_symm_apply (b.coord j)) f
  exact (simpleScalar_smul_id k _).symm.trans (congrArg (· • 𝟙 S) h)

omit [Fintype J] in
theorem projection_eq (p : PivotalStructure C) (j : J) :
    projection b j =
      pivotalDimension k p S • (BlockNorm.exists_trace_test p (b.coord j)).choose := by
  let y := (BlockNorm.exists_trace_test p (b.coord j)).choose
  apply (simplePairingEquiv k S X).injective
  apply LinearMap.ext
  intro f
  rw [projection,LinearEquiv.apply_symm_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  have h : comparisonTrace k p.iso S (f ≫ y) = b.coord j f :=
    (BlockNorm.exists_trace_test p (b.coord j)).choose_spec f
  exact h.symm.trans (quantumTrace_comp_simple k (X := S) (p.iso.app S) f y)

theorem projection_le (p : PivotalStructure C) (w : AbsoluteValue k ℝ≥0)
    (c : Basis K k (X ⟶ S)) {δ : k} (hδ : δ ≠ 0)
    (hi : basisSize w (b.tensorProduct c) (δ • inversePairing p b) ≤ 1)
    (j : J) : basisSize w c (projection b j) ≤
      w (pivotalDimension k p S) * (w δ)⁻¹ := by
  have h := basisSize.row w b c
    (fun i => (BlockNorm.exists_trace_test p (b.coord i)).choose) δ hi j
  rw [basisSize.smul] at h
  rw [projection_eq b p,basisSize.smul]
  exact mul_le_mul_right ((le_inv_mul_iff₀ (w.pos hδ)).mpr h |>.trans (mul_one _).le) _

variable [∀ i, Simple (L i)]

def fromBases (hl : Function.Bijective (fun i => SimpleClass.of (L i)))
    (a : ∀ i, Basis (n i) k (L i ⟶ X)) : TreeFrame L X n where
  col i := a i
  row i := projection (a i)
  diag i j := by rw [col_projection,Basis.repr_self,Finsupp.single_eq_same,one_smul]
  off i j l h := by rw [col_projection,Basis.repr_self,Finsupp.single_apply,ite_eq_right h,zero_smul]
  total := by
    simp_rw [isotypicProjector_of_dualBasis k _ _ (col_projection _)]
    apply hom_ext_from_simple k
    intro i f
    obtain ⟨j,rfl⟩ := hl.2 i
    rw [Preadditive.comp_sum,Category.comp_id,Finset.sum_eq_single j]
    · rw [comp_simpleSupportProjector,ite_eq_left rfl]
    · intro l _ h
      rw [comp_simpleSupportProjector,ite_eq_right (fun e => h (hl.1 e.symm))]
    · simp

end TreeFrame
end CatLib.Frobenius
