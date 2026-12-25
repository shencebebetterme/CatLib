/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:01:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Nested
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Image
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Endomorphisms of the total product along an order map

Apply the given endomorphism on the interval from the first selected vertex
to the last. The complement acts by identities.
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

open Diagram
variable [BoundedOrder I] [BoundedOrder J] [BoundedOrder K] (F : C ⥤ D) [F.Monoidal]

/-- The image of the product of the whole chain. -/
abbrev total (I : Type*) [Preorder I] [BoundedOrder I] : Diagram C I ⥤ D := interval C (show (⊥ : I) ≤ ⊤ from bot_le) ⋙ F

/-- All natural endomorphisms of the total product. -/
abbrev Cochains (I : Type*) [Preorder I] [BoundedOrder I] := End (total F I)

variable {F}

omit [MonoidalCategory D] [F.Monoidal] in
theorem cochain_ext {s t : Cochains F I}
    (h : ∀ X, s.asHom.app X = t.asHom.app X) : s = t :=
  End.ext (NatTrans.ext (funext h))

/-- Extend a cochain along a monotone map, including constant maps. -/
def act (f : I →o J) : Cochains F I →* Cochains F J where
  toFun t := .of {
    app X := (image F X).extend (bot_le : ⊥ ≤ f ⊥)
      (f.monotone (bot_le : (⊥ : I) ≤ ⊤)) le_top (t.asHom.app (X.restrict f))
    naturality _ _ u :=
      extend_natural (bot_le : ⊥ ≤ f ⊥) (f.monotone (bot_le : (⊥ : I) ≤ ⊤)) le_top
        ((Diagram.map F J).map u) (t.asHom.naturality ((restriction C f).map u)) }
  map_one' := cochain_ext fun _ => extend_id _ _ _ _
  map_mul' _ _ := cochain_ext fun _ => extend_comp _ _ _ _ _ _

theorem act_app (f : I →o J) (t : Cochains F I) (X : Diagram C J) :
    (act f t).asHom.app X =
      (image F X).extend (bot_le : ⊥ ≤ f ⊥)
        (f.monotone (bot_le : (⊥ : I) ≤ ⊤)) le_top (t.asHom.app (X.restrict f)) := rfl

@[simp] theorem act_id (t : Cochains F I) : act (OrderHom.id : I →o I) t = t :=
  cochain_ext fun X => (image F X).extend_self (bot_le : (⊥ : I) ≤ ⊤) _

theorem act_comp (f : I →o J) (g : J →o K) (t : Cochains F I) :
    act (g.comp f) t = act g (act f t) := by
  apply cochain_ext
  intro X
  rw [act_app, act_app, act_app]
  exact ((image F X).extend_extend (bot_le : ⊥ ≤ g ⊥)
    (g.monotone (bot_le : (⊥ : J) ≤ f ⊥))
    (g.monotone (f.monotone (bot_le : (⊥ : I) ≤ ⊤)))
    (g.monotone (le_top : f ⊤ ≤ (⊤ : J))) le_top _).symm

variable (R : Type*) [CommRing R] [Preadditive D] [MonoidalPreadditive D]
  [Linear R D] [MonoidalLinear R D]

/-- Extension along every order map is an algebra homomorphism. -/
def actAlg (f : I →o J) : Cochains F I →ₐ[R] Cochains F J :=
  AlgHom.ofLinearMap {
    toFun := act f
    map_add' := by
      intro s t
      apply cochain_ext
      intro X
      simp only [act_app, End.add_asHom, NatTrans.app_add, extend, append, prepend,
        MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := by
      intro r t
      apply cochain_ext
      intro X
      simp only [act_app, End.smul_asHom, NatTrans.app_smul, RingHom.id_apply, extend, append,
        prepend, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul] } (map_one (act f)) (map_mul (act f))

end CatLib.TensorNerve
