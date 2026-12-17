/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:18:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockFrame

/-! # Uniform tensor estimate from the two changes of coordinates

In (6.2) of Hexagon 2612.01644v2 the decomposition of a product word
need not be the product decomposition. Resolve each tensor of blocks
in a fixed frame. Only individual entries in the two transition matrices
and the fixed tensor tables enter the final bound.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {I : Type*} {F : I → C} {Word : C → Prop} {p : PivotalStructure C}
  {v : AbsoluteValue k ℝ≥0} {A B D E : C}

theorem BlockFrame.expand (a : BlockFrame F A) (b : BlockFrame F B) (f : A ⟶ B) :
    f = ∑ i, ∑ j, a.π i ≫ a.entry b f i j ≫ b.ι j := by
  calc
    f = (∑ i, a.π i ≫ a.ι i) ≫ f ≫ (∑ j, b.π j ≫ b.ι j) := by
      rw [a.total, b.total, Category.id_comp, Category.comp_id]
    _ = _ := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, entry, Category.assoc]
      exact Finset.sum_comm

namespace WordFrame
variable (t : WordFrame Word F p v)

/-- Insert two resolutions of the identity between a column, a fixed
operation on the blocks and a row. -/
theorem sandwich_le {i j : I} (a : BlockFrame F A) (b : BlockFrame F B)
    (x : F i ⟶ A) (f : A ⟶ B) (y : B ⟶ F j) (L M N : ℝ≥0)
    (hx : ∀ r, t.q (x ≫ a.π r) ≤ L)
    (hf : ∀ r l, t.q (a.entry b f r l) ≤ M)
    (hy : ∀ l, t.q (b.ι l ≫ y) ≤ N) :
    t.q (x ≫ f ≫ y) ≤ t.K ^ 2 * (L * M * N) := by
  rw [a.expand b f]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine t.q_sum_le _ _ fun r ↦ t.q_sum_le _ _ fun l ↦ ?_
  rw [← Category.assoc x]
  refine (t.comp_le _ _).trans ?_
  have hh := (t.comp_le (a.entry b f r l) (b.ι l ≫ y)).trans
    (mul_le_mul_right (mul_le_mul' (hf r l) (hy l)) _)
  exact (mul_le_mul_right (mul_le_mul' (hx r) hh) _).trans_eq (by ring)

/-- The two transition bounds are for the column and the row separately.
The table estimate deals only with maps between the fixed objects `F i`. -/
theorem b_tensor_le (s : WordMoves Word) (split : ∀ i j, BlockFrame F (F i ⊗ F j))
    (R : ℝ≥0)
    (table : ∀ {i j l m : I} (x : F i ⟶ F j) (y : F l ⟶ F m) r u,
      t.q ((split i l).entry (split j m) (x ⊗ₘ y) r u) ≤ R * (t.q x * t.q y))
    (col : ∀ {U V} (hu : Word U) (hv : Word V) a i j r,
      t.q ((t.frame (s.tensor hu hv)).ι a ≫ ((t.frame hu).π i ⊗ₘ (t.frame hv).π j) ≫
        (split ((t.frame hu).label i) ((t.frame hv).label j)).π r) ≤ R)
    (row : ∀ {U V} (hu : Word U) (hv : Word V) a i j r,
      t.q ((split ((t.frame hu).label i) ((t.frame hv).label j)).ι r ≫
        ((t.frame hu).ι i ⊗ₘ (t.frame hv).ι j) ≫ (t.frame (s.tensor hu hv)).π a) ≤ R)
    (ha : Word A) (hb : Word B) (hd : Word D) (he : Word E)
    (f : A ⟶ B) (g : D ⟶ E) : t.b (f ⊗ₘ g) ≤ (t.K ^ 2 * R ^ 3) * (t.b f * t.b g) := by
  apply (t.b_le_iff (s.tensor ha hd) (s.tensor hb he) _ _).mpr
  intro l m
  conv_lhs => rw [(t.frame ha).expand (t.frame hb) f, (t.frame hd).expand (t.frame he) g]
  simp only [BlockFrame.entry, sum_tensor, tensor_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine t.q_sum_le _ _ fun r ↦ t.q_sum_le _ _ fun u ↦
    t.q_sum_le _ _ fun i ↦ t.q_sum_le _ _ fun j ↦ ?_
  let x := (t.frame ha).entry (t.frame hb) f i j
  let y := (t.frame hd).entry (t.frame he) g r u
  have hh := t.sandwich_le (split ((t.frame ha).label i) ((t.frame hd).label r))
    (split ((t.frame hb).label j) ((t.frame he).label u))
    ((t.frame (s.tensor ha hd)).ι l ≫ ((t.frame ha).π i ⊗ₘ (t.frame hd).π r))
    (x ⊗ₘ y) (((t.frame hb).ι j ⊗ₘ (t.frame he).ι u) ≫ (t.frame (s.tensor hb he)).π m)
    R (R * (t.b f * t.b g)) R
    (fun z ↦ by rw [Category.assoc]; exact col ha hd l i r z)
    (fun z w ↦ (table x y z w).trans (mul_le_mul_right (mul_le_mul'
      (t.entry_le_b ha hb f i j) (t.entry_le_b hd he g r u)) _))
    (fun z ↦ row hb he m j u z)
  simp only [Category.assoc, ← tensorHom_comp_tensorHom, x, y, BlockFrame.entry] at hh ⊢
  exact hh.trans_eq (by ring)

end WordFrame
end CatLib.Frobenius
