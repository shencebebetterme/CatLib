/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:39:52 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.RelativeCenterCriterion
public import CatLib.FusionCategory.SuperWitt.ProductExistence

/-! # A single relative center for a pair of super-Witt equivalent categories

The product of one category and the reverse of the other is a relative
center precisely when the two classes coincide. A comparison with that
center transports both complementary embeddings at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z W : Model k}

/-- Transport complementary embeddings through a braided equivalence of
the ambient models. The choice of a marking of the target center is free. -/
theorem Product.transport (p : Product X Y Z) (E : LinearBraidedEquivalence k Z.C W.C) :
    Nonempty (Product X Y W) := by
  let := SimpleClass.fintype k Z.C
  let e : LinearBraidedEmbedding k Z.C W.C :=
    { F := E.equiv.functor, ff := E.equiv.fullyFaithfulFunctor }
  obtain ⟨s,⟨q⟩⟩ := exists_product_of_dimension (p.left.trans e) (p.right.trans e)
    (fun x y => (p.centralizes x y).map E.equiv.functor)
    (by rw [← fusionGlobalFPDim_equivalence k E.equiv, p.fpDim])
  exact ⟨⟨q.left,q.right,q.centralizer,q.base_transparent⟩⟩

theorem Product.zero_iff_class_eq (p : Product X Y.reverse Z) :
    classOf Z = 0 ↔ classOf X = classOf Y := by
  rw [← p.add, reverse_class, ← sub_eq_add_neg, sub_eq_zero]

theorem Product.isRelativeCenter_iff (p : Product X Y.reverse Z) :
    IsRelativeCenter Z ↔ classOf X = classOf Y :=
  (class_eq_zero_iff_isRelativeCenter Z).symm.trans p.zero_iff_class_eq

theorem class_eq_iff_commonRelativeCenter (X Y : Model k) :
    classOf X = classOf Y ↔
      ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : FusionCategory k B) (T : Over k B),
        Nonempty (Product X Y.reverse T.center) := by
  constructor
  · intro h
    obtain ⟨Z,⟨p⟩⟩ := exists_product X Y.reverse
    obtain ⟨B,c,f,T,⟨e⟩⟩ := p.isRelativeCenter_iff.mpr h
    exact ⟨B,c,f,T,p.transport (W := T.center) e⟩
  · rintro ⟨B,c,f,T,⟨p⟩⟩
    exact p.zero_iff_class_eq.mp (center_zero T)

end CatLib.SuperWitt
