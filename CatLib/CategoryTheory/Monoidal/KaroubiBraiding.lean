/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KaroubiTensor

/-! # Braided and symmetric structure on idempotent summands -/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

def crossing (P Q : Karoubi C) : P ⊗ Q ≅ Q ⊗ P :=
  restrictIso _ _ (β_ P.X Q.X) (braiding_naturality P.p Q.p)

theorem braid (P Q : Karoubi C) :
    Restricts (crossing P Q).hom (β_ P.X Q.X).hom :=
  restrict_spec _ _ _ (braiding_naturality P.p Q.p)

omit [BraidedCategory C] in
theorem assocInv (P Q R : Karoubi C) :
    Restricts (α_ P Q R).inv (α_ P.X Q.X R.X).inv :=
  restrict_spec _ _ _ (associator_inv_naturality P.p Q.p R.p)

instance : BraidedCategory (Karoubi C) where
  braiding := crossing
  braiding_naturality_right X _ _ f :=
    (((identity X).tensor (self f)).comp (braid _ _)).eq
      ((braid _ _).comp ((self f).tensor (identity X))) (braiding_naturality _ _)
  braiding_naturality_left f Z :=
    (((self f).tensor (identity Z)).comp (braid _ _)).eq
      ((braid _ _).comp ((identity Z).tensor (self f))) (braiding_naturality _ _)
  hexagon_forward X Y Z :=
    ((assoc X Y Z).comp ((braid X (Y ⊗ Z)).comp (assoc Y Z X))).eq
      (((braid X Y).tensor (identity Z)).comp ((assoc Y X Z).comp
        ((identity Y).tensor (braid X Z))))
      (by rw [tensorHom_id, id_tensorHom]; exact hexagon_forward _ _ _)
  hexagon_reverse X Y Z :=
    ((assocInv X Y Z).comp ((braid (X ⊗ Y) Z).comp (assocInv Z X Y))).eq
      (((identity X).tensor (braid Y Z)).comp ((assocInv X Z Y).comp
        ((braid X Z).tensor (identity Y))))
      (by rw [tensorHom_id, id_tensorHom]; exact hexagon_reverse _ _ _)

instance {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] :
    SymmetricCategory (Karoubi D) where
  symmetry X Y := ((braid X Y).comp (braid Y X)).eq (identity _) (SymmetricCategory.symmetry _ _)

end CatLib.KaroubiTensor
