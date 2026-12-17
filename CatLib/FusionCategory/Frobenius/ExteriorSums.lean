/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:51:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorSource

/-! # Pairing sums with independent decompositions -/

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
    {I S : Type}
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal] (L : I → C)
local notation "J" => T.tensor.obj

namespace Exterior
variable {L} {X Y Z U : C}
    (x : SumFrame L X) (y : SumFrame L Y) (z : SumFrame L Z) (u : SumFrame L U)
    {d : FusionTree I × FusionTree I → ℕ} (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0)
open SumFrame


def exteriorMap (f : X ⟶ Y) (g : Z ⟶ U) :
    (J).obj (X,mop Z) ⟶ (J).obj (Y,mop U) := (J).map (f ×ₘ g.mop)

omit [T.tensor.obj.Monoidal] in
theorem exteriorMap_id : exteriorMap T (𝟙 X) (𝟙 Y) = 𝟙 _ := (J).map_id (X,mop Y)

omit [T.tensor.obj.Monoidal] in
theorem exteriorMap_comp {V W : C} (f : X ⟶ Y) (g : Z ⟶ U) (a : Y ⟶ V) (b : U ⟶ W) :
    exteriorMap T f g ≫ exteriorMap T a b = exteriorMap T (f ≫ a) (g ≫ b) :=
  ((J).map_comp (f ×ₘ g.mop) (a ×ₘ b.mop)).symm

omit [T.tensor.obj.Monoidal] in
theorem exteriorMap_total :
    ∑ i : Fin (x.size * y.size), exteriorMap T (x.π (pair x y i).1 ≫ x.ι (pair x y i).1)
      (y.π (pair x y i).2 ≫ y.ι (pair x y i).2) = 𝟙 _ := by
  rw [← exteriorMap_id (X := X) (Y := Y), ← x.total, ← y.total, exteriorMap,
    ← deligneHom_tmul, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, deligneHom_tmul]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (pair x y) _ _ fun _ => rfl

def sums : SumFrame (line T L) ((J).obj (X,mop Y)) where
  size := x.size * y.size
  label i := leaf (x.label (pair x y i).1, y.label (pair x y i).2)
  ι i := exteriorMap T (x.ι (pair x y i).1) (y.ι (pair x y i).2)
  π i := exteriorMap T (x.π (pair x y i).1) (y.π (pair x y i).2)
  diag i := by
    rw [exteriorMap_comp, x.diag, y.diag, exteriorMap_id]
    rfl
  off i j hne := by
    rw [exteriorMap_comp]
    by_cases he : (pair x y i).1 = (pair x y j).1
    · rw [y.off _ _ (fun h => hne ((pair x y).injective (Prod.ext he h))),
        exteriorMap, ← deligneHom_tmul, TensorProduct.tmul_zero, map_zero]
    · rw [x.off _ _ he, exteriorMap, ← deligneHom_tmul, TensorProduct.zero_tmul, map_zero]
  total := by
    simp only [exteriorMap_comp]
    exact exteriorMap_total T x y

theorem leaf_le (a b c e : FusionTree I) (f : a.obj L ⟶ b.obj L) (g : c.obj L ⟶ e.obj L) :
    (lattice T l).sizes w (leaf (a,c)) (leaf (b,e)) (exteriorMap T f g) ≤
      l.sizes w a b f * l.sizes w c e g := by
  rw [size]
  let m := layout T L (leaf (a,c))
  let n := layout T L (leaf (b,e))
  have h : exteriorMap T f g = m.map n f g := by
    simp [m,n,Box.map,layout,exteriorMap]
    exact (Category.id_comp _).symm
  rw [h]
  exact m.map_le n l w f g

theorem sums_le (f : X ⟶ Y) (g : Z ⟶ U) :
    norm (sums T x z) (sums T y u) (lattice T l) w (exteriorMap T f g) ≤
      norm x y l w f * norm z u l w g := by
  rw [norm_le_iff]
  intro i j
  dsimp only [BlockFrame.entry,sums]
  rw [exteriorMap_comp,exteriorMap_comp]
  exact (leaf_le T l w _ _ _ _ _ _).trans
    (mul_le_mul' (entry_le x y l w f (pair x z i).1 (pair y u j).1)
      (entry_le z u l w g (pair x z i).2 (pair y u j).2))

end Exterior
end CatLib.Frobenius.FusionTree
