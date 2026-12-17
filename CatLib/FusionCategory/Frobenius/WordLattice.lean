/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:35:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperationBounds

/-! # Uniform trace comparison on word Hom spaces

The right hand bound on the duality defect uses a single scalar δ
for all word pairs. The testing arrow is obtained directly from a
maximal coordinate of the given arrow.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory Semisimple FusionCenter Module Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C]
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k L d)
    (p : PivotalStructure C) (δ : k)
    (ar : S → Arrow L) (w : AbsoluteValue k ℝ≥0)

structure WordLattice (l : Lattice k L d) : Prop where
  id : ∀ x, l.sizes w x x (𝟙 _) ≤ 1
  comp : ∀ x y z f g, l.sizes w x z (f ≫ g) ≤ l.sizes w x y f * l.sizes w y z g
  tensor : ∀ x y z t f g, l.sizes w (node x z) (node y t) (f ⊗ₘ g) ≤
    l.sizes w x y f * l.sizes w z t g
  trace : ∀ x y f g, w (comparisonTrace k p.iso (x.obj L) (f ≫ g)) ≤
    l.sizes w x y f * l.sizes w y x g
  test : ∀ x y (f : x.obj L ⟶ y.obj L), f ≠ 0 →
    ∃ g : y.obj L ⟶ x.obj L, 0 < l.sizes w y x g ∧
      l.sizes w x y f * l.sizes w y x g ≤ (w δ)⁻¹ * w (comparisonTrace k p.iso (x.obj L) (f ≫ g))
  fixed : ∀ s, l.sizes w (ar s).src (ar s).tgt (ar s).hom ≤ 1

theorem word_lattice (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (g : GroupTuple d k)
    (h : ∀ o, (operations base p δ ar o).Integral w g) :
    WordLattice p δ ar w (base.move g) where
  id x := id_le base p δ ar w g x (h _)
  comp x y z := comp_le base p δ ar w hw g x y z (h _)
  tensor x y z t := tensor_le base p δ ar w hw g x y z t (h _)
  trace x y := trace_le base p δ ar w hw g x y (h _)
  test x y := test_of_inversePairing w p (base.move g x y) (base.move g y x) δ hδ
    (inverse_le base p δ ar w g x y (h _))
  fixed s := fixed_le base p δ ar w g s (h _)

namespace WordLattice
variable {p δ ar w} {l : Lattice k L d} (h : WordLattice p δ ar w l)

include h in
omit [IsAlgClosed k] in
theorem size_id (x : FusionTree I) (hx : 𝟙 (x.obj L) ≠ 0) :
    l.sizes w x x (𝟙 _) = 1 := by
  have hp : 0 < l.sizes w x x (𝟙 _) := basisSize.pos w (l x x) _ hx
  have hc := h.comp x x x (𝟙 _) (𝟙 _)
  rw [Category.id_comp] at hc
  exact le_antisymm (h.id x) (le_of_mul_le_mul_right (by rw [one_mul]; exact hc) hp)

include h in
omit [IsAlgClosed k] in
theorem iso_isometry (x y z : FusionTree I) (e : x.obj L ≅ y.obj L)
    (he : l.sizes w x y e.hom ≤ 1) (hi : l.sizes w y x e.inv ≤ 1)
    (f : y.obj L ⟶ z.obj L) :
    l.sizes w x z (e.hom ≫ f) = l.sizes w y z f := by
  refine le_antisymm ((h.comp x y z _ _).trans (mul_le_of_le_one_left zero_le he)) ?_
  have hb := (h.comp y x z e.inv (e.hom ≫ f)).trans (mul_le_of_le_one_left zero_le hi)
  rwa [Iso.inv_hom_id_assoc] at hb

end WordLattice
end CatLib.Frobenius.FusionTree
