/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:47:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorWords

/-! # Operations on the exterior word bases -/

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

include h

theorem id_le : basisSize w (a.basis a l) (𝟙 A) ≤ 1 :=
  (a.map_id ▸ a.map_le a l w (𝟙 _) (𝟙 _) :
    basisSize w (a.basis a l) (𝟙 A) ≤ _).trans (mul_le_one' (h.id _) (h.id _))

include hw

theorem comp_le (f : A ⟶ B) (g : B ⟶ D) :
    basisSize w (a.basis c l) (f ≫ g) ≤
      basisSize w (a.basis b l) f * basisSize w (b.basis c l) g := by
  refine basisSize.bilinear w hw _ _ _ (Linear.comp (S := k) A B D) ?_ f g
  rintro ⟨i,j⟩ ⟨m,n⟩
  change basisSize w (a.basis c l) (a.basis b l (i,j) ≫ b.basis c l (m,n)) ≤ 1
  rw [basis_apply, basis_apply, comp]
  refine (a.map_le c l w _ _).trans (mul_le_one' ?_ ?_)
  · exact (h.comp a.x b.x c.x _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))
  · exact (h.comp a.y b.y c.y _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))

variable [T.tensor.obj.Monoidal]

theorem tensor_le (f : A ⟶ B) (g : D ⟶ G) :
    basisSize w ((a.tensor c).basis (b.tensor e) l) (f ⊗ₘ g) ≤
      basisSize w (a.basis b l) f * basisSize w (c.basis e l) g := by
  refine basisSize.bilinear w hw _ _ _ (tensorHomLinear₂ k A B D G) ?_ f g
  rintro ⟨i,j⟩ ⟨m,n⟩
  change basisSize w _ (a.basis b l (i,j) ⊗ₘ c.basis e l (m,n)) ≤ 1
  rw [basis_apply, basis_apply, map_tensor]
  refine ((a.tensor c).map_le (b.tensor e) l w _ _).trans (mul_le_one' ?_ ?_)
  · exact (h.tensor a.x b.x c.x e.x _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))
  · exact (h.tensor c.y e.y a.y b.y _ _).trans
      (mul_le_one' (basisSize.basis_le _ _ _) (basisSize.basis_le _ _ _))

end Box
end CatLib.Frobenius.FusionTree
