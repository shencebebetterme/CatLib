/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:44:05 +08:00
-/
module

public import CatLib.TwoCategory.Fusion
public import CatLib.TwoCategory.Reconstruction

/-! # The tensor unit of a connected fusion 2-category as a generator -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.IsFusion
open CategoryTheory Bicategory
universe w v u t
variable {B : Type u} [Bicategory.{w,max v w} B] [Bicategory.Strict B]
    {k : Type t} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    {G : MonoidStructure B}

/-- For a connected fusion 2-category, the comparison at the unit
is a biequivalence of the underlying bicategories with modules over Ω.
No tensor structure on that module bicategory is used. -/
def reconstruction (h : IsFusion k G) (hc : Connected B) :
    Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G.unit)) := by
  letI := h.finite
  exact Comparison.reconstruction k (h.unit_generates hc)

/-- The underlying comparison on objects is the category of incoming
1-cells from the tensor unit. -/
theorem reconstruction_obj (h : IsFusion k G) (hc : Connected B) (X : B) :
    ((h.reconstruction hc).functor.obj X).carrier = (G.unit ⟶ X) := rfl

end CatLib.TwoCategory.Gray.IsFusion
