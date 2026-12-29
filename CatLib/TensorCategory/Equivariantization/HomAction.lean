/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:38 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.TensorCategory.Deequivariantization.Translation
public import Mathlib.RepresentationTheory.Character

/-! # The character of the action on a morphism space

Equivariant maps are precisely the invariants of conjugation by the
structure isomorphisms. Thus the finite group character formula computes
the dimension of an equivariant Hom space, including tensor channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Category* C]
    [CategoricalGroupAction G C] [Preadditive C] [Limits.HasBinaryProducts C] [Linear k C]
    [∀ g : G, (act C g).Linear k]

/-- Translation on the underlying morphisms of two equivariant objects. -/
def homAction (X Y : EquivariantObject G C) : Representation k G (X.obj ⟶ Y.obj) where
  toFun g := {
    toFun := translate g X Y
    map_add' := by intros; simp only [translate,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]
    map_smul' := by intros; simp only [translate,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,RingHom.id_apply] }
  map_one' := LinearMap.ext (translate_one X Y)
  map_mul' g h := LinearMap.ext (translate_mul g h X Y)


variable (X Y : EquivariantObject G C)

/-- Forget the equivariance condition after recording it as invariance. -/
def homInvariants : (X ⟶ Y) ≃ₗ[k] (homAction k X Y).invariants where
  toFun f := ⟨f.hom,fun g => translate_hom g f⟩
  invFun f := ⟨f.val,fun g => (invariant_iff g X Y f.val).mp (f.property g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_eq_average [Fintype G] [Invertible (Nat.card G : k)]
    [Module.Finite k (X.obj ⟶ Y.obj)] :
    (Module.finrank k (X ⟶ Y) : k) =
      (Nat.card G : k)⁻¹ * ∑ g : G, (homAction k X Y).character g := by
  rw [(homInvariants k X Y).finrank_eq,
    Representation.card_inv_mul_sum_char_eq_finrank]

end CatLib.EquivariantObject
