/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:01:11 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Moving a central object across a crossing square

The half-braiding of a central object changes compatibility on the left
to compatibility on the right. The new object can be any representative
of the underlying central object.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.HalfBraiding
open MonoidalCategory
variable {K : Type*} [Category* K] [MonoidalCategory K] {m a b y n w : K}

theorem right_of_left (u : HalfBraiding y) (q : w ≅ y ⊗ m) (d : y ≅ n)
    (s : m ⊗ a ⟶ b ⊗ m) (r : w ⊗ a ⟶ b ⊗ w) (p : (m ⊗ n) ⊗ a ⟶ b ⊗ (m ⊗ n))
    (h : q.hom ▷ a ≫ (α_ y m a).hom ≫ y ◁ s ≫ (α_ y b m).inv ≫ (u.β b).hom ▷ m =
      r ≫ b ◁ q.hom ≫ (α_ b y m).inv)
    (v : (q.hom ≫ (u.β m).hom ≫ m ◁ d.hom) ▷ a ≫ p =
      r ≫ b ◁ (q.hom ≫ (u.β m).hom ≫ m ◁ d.hom)) :
    (α_ m n a).inv ≫ p = m ◁ (d.inv ▷ a ≫ (u.β a).hom ≫ a ◁ d.hom) ≫
      (α_ m a n).inv ≫ s ▷ n ≫ (α_ b m n).hom := by
  have t : (q.hom ≫ (u.β m).hom) ▷ a ≫ (α_ m y a).hom ≫ m ◁ (u.β a).hom ≫
      (α_ m a y).inv ≫ s ▷ y ≫ (α_ b m y).hom =
      r ≫ b ◁ q.hom ≫ b ◁ (u.β m).hom := by
    have e : (α_ y m a).hom ≫ (u.β (m ⊗ a)).hom = (u.β m).hom ▷ a ≫
        (α_ m y a).hom ≫ m ◁ (u.β a).hom ≫ (α_ m a y).inv := by
      rw [u.monoidal, Iso.hom_inv_id_assoc]
    rw [comp_whiskerRight,Category.assoc, ← reassoc_of% e, ← u.naturality_assoc, u.monoidal]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [reassoc_of% h,Iso.inv_hom_id_assoc]
  apply (cancel_epi (α_ m n a).hom).mp
  apply (cancel_epi ((q.hom ≫ (u.β m).hom ≫ m ◁ d.hom) ▷ a)).mp
  rw [Iso.hom_inv_id_assoc,v,whiskerLeft_comp,whiskerLeft_comp,
    ← Category.assoc q.hom,comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [← whiskerLeft_comp_assoc m (d.hom ▷ a),← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,whiskerLeft_id,
    Category.id_comp,associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    associator_naturality_right,reassoc_of% t]

end CategoryTheory.HalfBraiding
