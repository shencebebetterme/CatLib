/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedWords

/-! # Existence of frames from a covering of the simple classes -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]

namespace Presentations
attribute [local instance] Abelian.hasFiniteBiproducts

variable [∀ i, Simple (L i)] (h : Function.Surjective (fun i => SimpleClass.of (L i)))

include h in
theorem hasFrame (X : C) : Nonempty (SumFrame L X) := by
  obtain ⟨n,V,hs,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (i : Fin n) := hs i
  choose s ht using fun i => h (SimpleClass.of (V i))
  let d (i : Fin n) : L (s i) ≅ V i := Classical.choice (SimpleClass.of_eq_iff.mp (ht i))
  refine ⟨{
    size := n
    label := fun i => leaf (s i)
    ι := fun i => (d i).hom ≫ biproduct.ι V i ≫ e.inv
    π := fun i => e.hom ≫ biproduct.π V i ≫ (d i).inv
    diag := fun i => ?_
    off := fun i j hne => ?_
    total := ?_ }⟩
  · simp
  · simp [biproduct.ι_π_ne_assoc V hne]
  · simp only [Category.assoc,Iso.inv_hom_id_assoc]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _)]
    rw [← Preadditive.comp_sum,← Preadditive.sum_comp,biproduct.total]
    simp

def ofCover : Presentations k L where
  frame X := Classical.choice (hasFrame (k := k) h X)

end Presentations
end CatLib.Frobenius.FusionTree
