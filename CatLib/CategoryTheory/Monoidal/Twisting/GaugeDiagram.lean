/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:51:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Pullback

/-! # The two sides of the gauge diagram for associators

For a binary automorphism the odd product gives multiplication to the left.
The even product is multiplication to the right, transported by the original
associator. Their action expresses exactly the monoidal functor diagram.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} (c : Aut (two A (𝟭 C)))

theorem odd_hom :
    (odd A c).asIso.hom = (multiplyLeft (A := A) c.asIso).hom := by
  change (face23 A (𝟭 C) c * face21 (identity A) c).asIso.hom = _
  rw [(odd_commute c c).eq]
  refine NatTrans.ext (funext fun ⟨⟨X,Y⟩,Z⟩ => ?_)
  change (face23 A (𝟭 C) c).asIso.hom.app ((X,Y),Z) ≫
    (face21 (identity A) c).asIso.hom.app ((X,Y),Z) = _
  rw [face21_identity, face23_hom]
  rfl

variable [A.Coherent]

theorem even_hom :
    (even A c).asIso.hom = (original A).val.hom ≫
      (multiplyRight (A := A) c.asIso).hom ≫ (original A).val.inv := by
  change (face20 A (𝟭 C) c * face22 (identity A) c).asIso.hom = _
  rw [(even_commute c c).eq]
  refine NatTrans.ext (funext fun ⟨⟨X,Y⟩,Z⟩ => ?_)
  change (face20 A (𝟭 C) c).asIso.hom.app ((X,Y),Z) ≫
    (face22 (identity A) c).asIso.hom.app ((X,Y),Z) = _
  rw [face22_identity, face20_hom]
  simp only [CategoryTheory.Functor.id_obj, assoc, IsIso.inv_hom_id_assoc, NatTrans.comp_app]
  change _ = A.α X Y Z ≫ (A.left X (c.asIso.hom.app (Y,Z)) ≫
    c.asIso.hom.app (X,A.tensor Y Z)) ≫ inv (A.α X Y Z)
  rw [assoc (A.left _ _)]

omit [A.Coherent] in
theorem compatible_iff_paths (u v : Constraint A) :
    Compatible (A := replace u) (B := replace v) (F := 𝟭 C) c.asIso ↔
      (multiplyLeft (A := A) c.asIso).hom ≫ u.hom =
        v.hom ≫ (multiplyRight (A := A) c.asIso).hom := by
  have he (X Y Z : C) :
      ((multiplyLeft (A := A) c.asIso).hom ≫ u.hom).app ((X,Y),Z) =
      A.right (c.asIso.hom.app (X,Y)) Z ≫ c.asIso.hom.app (A.tensor X Y,Z) ≫
        u.hom.app ((X,Y),Z) := assoc _ _ _
  constructor
  · intro h
    exact NatTrans.ext (funext fun ⟨⟨X,Y⟩,Z⟩ => (he X Y Z).trans (h X Y Z))
  · intro h X Y Z
    rw [h] at he
    exact (he X Y Z).symm

theorem associator_gauge_iff (u v : Constraint A) :
    odd A c * diff (original A).val v = diff (original A).val u * even A c ↔
      Compatible (A := replace u) (B := replace v) (F := 𝟭 C) c.asIso := by
  rw [compatible_iff_paths]
  have eq {a b : Aut (three A (𝟭 C))} : a = b ↔ a.asIso.hom = b.asIso.hom :=
    ⟨by rintro rfl; rfl, fun e => Aut.ext (Iso.ext e)⟩
  rw [eq]
  simp only [Aut.mul_asIso, Iso.trans_hom, odd_hom, even_hom, diff,
    Iso.symm_hom, assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left]
  rw [v.inv_comp_eq, ← assoc v.hom, u.eq_comp_inv]

end CatLib.Twisting
