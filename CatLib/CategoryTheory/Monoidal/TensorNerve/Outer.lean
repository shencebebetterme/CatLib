/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:13:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.TernaryTransport
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Outer cofaces of a ternary automorphism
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

theorem ternary_face0 :
    (automorphisms (𝟭 C)).δ 0 (threeAut (𝟭 C) s) = fourAut (𝟭 C) (face30 (ofMonoidal C) s) := by
  apply aut_toEnd_injective
  apply (transportEnd_eq (quaternary C) (fourIso (𝟭 C)) (face30 (ofMonoidal C) s).toEnd
    (act (δ (n := 3) 0).toOrderHom (threeEnd (𝟭 C) s.toEnd))).mpr
  intro X
  let a := (show (0 : Fin 5) ≤ 1 by decide)
  let b := (show (1 : Fin 5) ≤ 2 by decide)
  let c := (show (2 : Fin 5) ≤ 3 by decide)
  let d := (show (3 : Fin 5) ≤ 4 by decide)
  rw [act_id_app]
  let Y := image (𝟭 C) X
  change (mul4 Y a b c d).hom ≫ X.extend a ((b.trans c).trans d) (le_refl 4)
    ((mul3 Y b c d).inv ≫ s.asIso.hom.app ((X.edge b,X.edge c),X.edge d) ≫
      (mul3 Y b c d).hom) =
      (face30 (ofMonoidal C) s).asIso.hom.app (((X.edge a,X.edge b),X.edge c),X.edge d) ≫
        (mul4 Y a b c d).hom
  erw [image_id_mul4, image_triple]
  rw [extend, append_self, mul4_first, Category.assoc, Category.assoc,
    Category.assoc, mul_prepend, ← whiskerLeft_comp_assoc, triple_spec, whiskerLeft_comp,
    Category.assoc]
  erw [ternary_first_assoc]

theorem ternary_face4 :
    (automorphisms (𝟭 C)).δ 4 (threeAut (𝟭 C) s) = fourAut (𝟭 C) (face34 (ofMonoidal C) s) := by
  apply aut_toEnd_injective
  apply (transportEnd_eq (quaternary C) (fourIso (𝟭 C)) (face34 (ofMonoidal C) s).toEnd
    (act (δ (n := 3) 4).toOrderHom (threeEnd (𝟭 C) s.toEnd))).mpr
  intro X
  let a := (show (0 : Fin 5) ≤ 1 by decide)
  let b := (show (1 : Fin 5) ≤ 2 by decide)
  let c := (show (2 : Fin 5) ≤ 3 by decide)
  let d := (show (3 : Fin 5) ≤ 4 by decide)
  rw [act_id_app]
  let Y := image (𝟭 C) X
  change (mul4 Y a b c d).hom ≫ X.extend (le_refl 0) ((a.trans b).trans c) d
    ((mul3 Y a b c).inv ≫ s.asIso.hom.app ((X.edge a,X.edge b),X.edge c) ≫
      (mul3 Y a b c).hom) =
      (face34 (ofMonoidal C) s).asIso.hom.app (((X.edge a,X.edge b),X.edge c),X.edge d) ≫
        (mul4 Y a b c d).hom
  erw [image_id_mul4, image_triple]
  rw [extend, prepend_self, mul4_last, Category.assoc, mul_append,
    ← comp_whiskerRight_assoc, triple_spec, comp_whiskerRight, Category.assoc]
  erw [← tensorHom_id (s.asIso.hom.app _) (X.edge d)]
  rfl

end Low

end CatLib.TensorNerve
