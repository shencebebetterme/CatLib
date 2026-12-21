/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:38:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Generators
public import CatLib.CategoryTheory.Linear.Generators.Free

/-! # Recognition of a direct sum of fully faithful functors -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

namespace Decomposition

variable (D : Decomposition P) {N : Type*} [Category* N] (B : ι → N ⥤ M)

include D
theorem free (f : ∀ i (x y : N), Function.Bijective (fun g : x ⟶ y => (B i).map g))
    (p : ∀ i x, (P i).obj ((B i).obj x))
    (q : ∀ i X, (P i).obj X → ∃ x, Nonempty ((B i).obj x ≅ X)) :
    SumGenerators.Free B where
  maps := f
  disjoint e a b := D.disjoint (p _ a) (p _ b) e
  generates X := by
    obtain ⟨r⟩ := D.generates X
    choose x t using fun j => q (r.idx j).index _ (r.idx j).mem
    let e (j) := (t j).some
    refine ⟨⟨r.n,fun j => ((r.idx j).index,x j),fun j => r.p j ≫ (e j).inv,
      fun j => (e j).hom ≫ r.j j,?_,?_,?_⟩⟩
    · simpa only [assoc,Iso.inv_hom_id_assoc] using! r.total
    · intro j
      erw [assoc,← assoc (r.j j),r.retract,id_comp,Iso.hom_inv_id]
    · intro i j h
      erw [assoc,← assoc (r.j i),r.orth i j h,zero_comp,comp_zero]

end Decomposition
end CatLib.Topologizing
