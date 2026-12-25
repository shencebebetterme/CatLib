/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:13:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.TernaryTransport
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Inner cofaces of a ternary automorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
variable (s : Aut (three (ofMonoidal C) (𝟭 C)))

theorem ternary_face1 :
    (automorphisms (𝟭 C)).δ 1 (threeAut (𝟭 C) s) = fourAut (𝟭 C) (face31 (ofMonoidal C) s) := by
  apply aut_toEnd_injective
  apply (transportEnd_eq (quaternary C) (fourIso (𝟭 C)) (face31 (ofMonoidal C) s).toEnd
    (act (δ (n := 3) 1).toOrderHom (threeEnd (𝟭 C) s.toEnd))).mpr
  intro X
  let a := (show (0 : Fin 5) ≤ 1 by decide)
  let b := (show (1 : Fin 5) ≤ 2 by decide)
  let c := (show (2 : Fin 5) ≤ 3 by decide)
  let d := (show (3 : Fin 5) ≤ 4 by decide)
  rw [act_id_app]
  let Y := image (𝟭 C) X
  change (mul4 Y a b c d).hom ≫ X.extend (le_refl 0) (((a.trans b).trans c).trans d) (le_refl 4)
    ((mul3 Y (a.trans b) c d).inv ≫ s.asIso.hom.app ((X.edge (a.trans b),X.edge c),X.edge d) ≫
      (mul3 Y (a.trans b) c d).hom) =
      (face31 (ofMonoidal C) s).asIso.hom.app (((X.edge a,X.edge b),X.edge c),X.edge d) ≫
        (mul4 Y a b c d).hom
  erw [image_id_mul4, image_triple]
  rw [extend_self, mul4_first_pair, Category.assoc, triple_spec]
  erw [triple_left_assoc]
  rfl

theorem ternary_face2 :
    (automorphisms (𝟭 C)).δ 2 (threeAut (𝟭 C) s) = fourAut (𝟭 C) (face32 (ofMonoidal C) s) := by
  apply aut_toEnd_injective
  apply (transportEnd_eq (quaternary C) (fourIso (𝟭 C)) (face32 (ofMonoidal C) s).toEnd
    (act (δ (n := 3) 2).toOrderHom (threeEnd (𝟭 C) s.toEnd))).mpr
  intro X
  let a := (show (0 : Fin 5) ≤ 1 by decide)
  let b := (show (1 : Fin 5) ≤ 2 by decide)
  let c := (show (2 : Fin 5) ≤ 3 by decide)
  let d := (show (3 : Fin 5) ≤ 4 by decide)
  rw [act_id_app]
  let Y := image (𝟭 C) X
  change (mul4 Y a b c d).hom ≫ X.extend (le_refl 0) ((a.trans (b.trans c)).trans d) (le_refl 4)
    ((mul3 Y a (b.trans c) d).inv ≫ s.asIso.hom.app ((X.edge a,X.edge (b.trans c)),X.edge d) ≫
      (mul3 Y a (b.trans c) d).hom) =
      (face32 (ofMonoidal C) s).asIso.hom.app (((X.edge a,X.edge b),X.edge c),X.edge d) ≫
        (mul4 Y a b c d).hom
  erw [image_id_mul4, image_triple]
  rw [extend_self, mul4_middle_pair, Category.assoc, Category.assoc, triple_spec]
  erw [triple_middle_assoc, ternary_middle_assoc]

theorem ternary_face3 :
    (automorphisms (𝟭 C)).δ 3 (threeAut (𝟭 C) s) = fourAut (𝟭 C) (face33 (ofMonoidal C) s) := by
  apply aut_toEnd_injective
  apply (transportEnd_eq (quaternary C) (fourIso (𝟭 C)) (face33 (ofMonoidal C) s).toEnd
    (act (δ (n := 3) 3).toOrderHom (threeEnd (𝟭 C) s.toEnd))).mpr
  intro X
  let a := (show (0 : Fin 5) ≤ 1 by decide)
  let b := (show (1 : Fin 5) ≤ 2 by decide)
  let c := (show (2 : Fin 5) ≤ 3 by decide)
  let d := (show (3 : Fin 5) ≤ 4 by decide)
  rw [act_id_app]
  let Y := image (𝟭 C) X
  change (mul4 Y a b c d).hom ≫ X.extend (le_refl 0) ((a.trans b).trans (c.trans d)) (le_refl 4)
    ((mul3 Y a b (c.trans d)).inv ≫ s.asIso.hom.app ((X.edge a,X.edge b),X.edge (c.trans d)) ≫
      (mul3 Y a b (c.trans d)).hom) =
      (face33 (ofMonoidal C) s).asIso.hom.app (((X.edge a,X.edge b),X.edge c),X.edge d) ≫
        (mul4 Y a b c d).hom
  erw [image_id_mul4, image_triple]
  rw [extend_self, mul4_last_pair, Category.assoc, Category.assoc, triple_spec]
  erw [triple_right_assoc, ternary_last_assoc]

end Low

end CatLib.TensorNerve
