/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:23:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumNorm

/-! # Multiplying two specified sums of words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits MonoidalPreadditive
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

def one (L : I → C) (t : FusionTree I) : SumFrame L (t.obj L) where
  size := 1
  label _ := t
  ι _ := 𝟙 _
  π _ := 𝟙 _
  diag _ := Category.id_comp _
  off _ _ h := (h (Subsingleton.elim ..)).elim
  total := by simp

theorem one_norm (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (s t : FusionTree I)
    (f : s.obj L ⟶ t.obj L) :
    norm (one (k := k) L s) (one (k := k) L t) a w f = a.sizes w s t f := by
  apply le_antisymm
  · rw [norm_le_iff]
    simp [one,BlockFrame.entry]
  · simpa only [one,BlockFrame.entry,Category.id_comp,Category.comp_id] using
      entry_le (one (k := k) L s) (one (k := k) L t) a w f (0 : Fin 1) (0 : Fin 1)

def pair : Fin (x.size * y.size) ≃ Fin x.size × Fin y.size := finProdFinEquiv.symm

def tensor : SumFrame L (X ⊗ Y) where
  size := x.size * y.size
  label i := node (x.label (pair x y i).1) (y.label (pair x y i).2)
  ι i := x.ι (pair x y i).1 ⊗ₘ y.ι (pair x y i).2
  π i := x.π (pair x y i).1 ⊗ₘ y.π (pair x y i).2
  diag i := by
    rw [tensorHom_comp_tensorHom,x.diag,y.diag,id_tensorHom_id]
  off i j hne := by
    rw [tensorHom_comp_tensorHom]
    by_cases he : (pair x y i).1 = (pair x y j).1
    · rw [y.off _ _ (fun h => hne ((pair x y).injective (Prod.ext he h))),tensor_zero]
    · rw [x.off _ _ he,zero_tensor]
  total := by
    simp only [tensorHom_comp_tensorHom]
    rw [← id_tensorHom_id (X₁ := X) (X₂ := Y),← x.total,← y.total,sum_tensor]
    simp only [tensor_sum]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (pair x y) _ _ fun _ => rfl

include h in
theorem tensor_le (f : X ⟶ Y) (g : Z ⟶ U) :
    norm (tensor x z) (tensor y u) a w (f ⊗ₘ g) ≤ norm x y a w f * norm z u a w g := by
  rw [norm_le_iff]
  intro i j
  dsimp only [BlockFrame.entry,tensor]
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  exact (h.tensor _ _ _ _ _ _).trans
    (mul_le_mul' (entry_le x y a w f (pair x z i).1 (pair y u j).1)
      (entry_le z u a w g (pair x z i).2 (pair y u j).2))

end SumFrame
end CatLib.Frobenius.FusionTree
