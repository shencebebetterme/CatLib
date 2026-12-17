/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:57:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeFrame

/-! # Dual rows under a change of a tree frame -/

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

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)

include hl in
omit [IsAlgClosed k] in
theorem row_transport (b : TreeFrame L Y n) (e : X ≅ Y)
    (he : ∀ i j, b.col i j = a.col i j ≫ e.hom) (i : I) (j : n i) :
    b.row i j = e.inv ≫ a.row i j := by
  have h (l : I) (t : n l) : b.col l t ≫ b.row i j =
      b.col l t ≫ e.inv ≫ a.row i j := by
    calc
      _ = a.col l t ≫ a.row i j := by
        by_cases hi : l = i
        · subst l
          by_cases hj : t = j
          · subst t; rw [diag,diag]
          · rw [b.off _ _ _ hj,a.off _ _ _ hj]
        · exact (distinct k hl hi _).trans (distinct k hl hi _).symm
      _ = _ := by rw [he,Category.assoc,Iso.hom_inv_id_assoc]
  have hb (f : Y ⟶ L i) : f = ∑ l, ∑ t, b.row l t ≫ b.col l t ≫ f := by
    simp only [← Category.assoc,← Preadditive.sum_comp,b.total,Category.id_comp]
  rw [hb (b.row i j),hb (e.inv ≫ a.row i j)]
  simp_rw [h]

end TreeFrame
end CatLib.Frobenius
