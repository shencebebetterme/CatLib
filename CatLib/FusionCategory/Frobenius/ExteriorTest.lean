/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:48:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorWords

/-! # Trace defect on a pair of words

The opposite basis witnesses for both factors give a test on the
whole exterior Hom space with defect δ², including non-pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open scoped NNReal Classical TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory k C] [FusionCategory k E]
    {I S : Type} {L : I → C}
    {T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E} {A B D G : E}
local notation "J" => T.tensor.obj

namespace Box
variable (a : Box T L A) (b : Box T L B) (c : Box T L D) (e : Box T L G)
    {d : FusionTree I × FusionTree I → ℕ} (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0)

variable {l w} {p : PivotalStructure C} {δ : k} {ar : S → Arrow L}
    (h : WordLattice p δ ar w l) (hw : IsNonarchimedean w)

variable [T.tensor.obj.Monoidal] [IsAlgClosed k] (hp : p.IsSpherical)

include hp

theorem trace_map (f : a.x.obj L ⟶ a.x.obj L) (g : a.y.obj L ⟶ a.y.obj L) :
    comparisonTrace k (delignePivotal k T p).iso A (a.map a f g) =
      comparisonTrace k p.iso _ f * comparisonTrace k p.iso _ g := by
  rw [map, comparisonTrace_cyclic k _ a.iso.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact deligneTrace_map k T p _ (fun X _ => delignePivotal_left k T p X)
    (fun Y _ => delignePivotal_right k T p hp Y) f g

include h

include hw in
theorem trace_le (f : A ⟶ B) (g : B ⟶ A) :
    w (comparisonTrace k (delignePivotal k T p).iso A (f ≫ g)) ≤
      basisSize w (a.basis b l) f * basisSize w (b.basis a l) g := by
  refine pairing_le w hw _ _ ((Linear.comp (S := k) A B A).compr₂
    (comparisonTrace k (delignePivotal k T p).iso A)) ?_ f g
  rintro ⟨i,j⟩ ⟨m,n⟩
  change w (comparisonTrace k _ _ (a.basis b l (i,j) ≫ b.basis a l (m,n))) ≤ 1
  rw [basis_apply, basis_apply, comp, trace_map _ hp, map_mul]
  apply mul_le_one'
  · exact (h.trace a.x b.x _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))
  · exact (h.trace a.y b.y _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))

theorem dual (i : Fin (d (a.x,b.x))) (j : Fin (d (a.y,b.y))) :
    ∃ g : B ⟶ A, basisSize w (b.basis a l) g ≤ (w (δ ^ 2))⁻¹ ∧
      ∀ f, comparisonTrace k (delignePivotal k T p).iso A (f ≫ g) =
        (a.basis b l).repr f (i,j) := by
  obtain ⟨u,hu,eu⟩ := h.dual_coordinate a.x b.x i
  obtain ⟨v,hv,ev⟩ := h.dual_coordinate a.y b.y j
  refine ⟨b.map a u v,?_,?_⟩
  · rw [map_pow, ← inv_pow, sq]
    exact (b.map_le a l w _ _).trans (mul_le_mul' hu hv)
  intro f
  conv_lhs => rw [← (a.basis b l).sum_repr f]
  rw [Preadditive.sum_comp, map_sum, Fintype.sum_prod_type]
  simp only [Linear.smul_comp, map_smul, smul_eq_mul, basis_apply, comp, trace_map _ hp,
    eu, ev, Basis.repr_self, Finsupp.single_apply]
  simp

theorem test (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ g : B ⟶ A, 0 < basisSize w (b.basis a l) g ∧
      basisSize w (a.basis b l) f * basisSize w (b.basis a l) g ≤
        (w (δ ^ 2))⁻¹ * w (comparisonTrace k (delignePivotal k T p).iso A (f ≫ g)) := by
  obtain ⟨⟨i,j⟩,hi⟩ := basisSize.maximum w (a.basis b l) f hf
  obtain ⟨g,hg,e⟩ := a.dual b h hp i j
  rw [← e] at hi
  have nz : g ≠ 0 := by
    intro hz
    rw [hz,comp_zero,map_zero,map_zero] at hi
    exact (basisSize.pos w _ f hf).ne' hi
  refine ⟨g,basisSize.pos w _ _ nz,?_⟩
  rw [← hi,mul_comm]
  exact mul_le_mul_left hg _

end Box
end CatLib.Frobenius.FusionTree
