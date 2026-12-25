/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:13:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Gap
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Commutation across a gap for the identity functor

For general monoidal functors the endomorphism on a gap need not be in the
image of the functor. For the identity the diagram map constructed on the
gap lets us apply naturality of the outer cochain.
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
variable [BoundedOrder I] [BoundedOrder J] [BoundedOrder K]

omit [BoundedOrder I] in
theorem image_id_extend (X : Diagram C I) {i j k l : I} (a : i ≤ j) (b : j ≤ k)
    (c : k ≤ l) (t : X.edge b ⟶ X.edge b) :
    (image (𝟭 C) X).extend a b c t = X.extend a b c t := by
  change ((X.mul _ c).inv ≫ 𝟙 _) ≫
    (((X.mul a b).inv ≫ 𝟙 _) ≫ X.edge a ◁ t ≫ 𝟙 _ ≫ (X.mul a b).hom) ▷
      X.edge c ≫ 𝟙 _ ≫ (X.mul _ c).hom = _
  simp only [extend, append, prepend, id_comp, comp_id]

theorem act_id_app (f : I →o K) (s : Cochains (𝟭 C) I) (X : Diagram C K) :
    (act f s).asHom.app X = X.extend (bot_le : ⊥ ≤ f ⊥)
      (f.monotone (bot_le : (⊥ : I) ≤ ⊤)) le_top (s.asHom.app (X.restrict f)) :=
  image_id_extend X _ _ _ _

omit [BoundedOrder K] in
/-- Centrality on the outer interval, before extending to the endpoints. -/
theorem gap_naturality {f : I →o K} {i j : K} {b : i ≤ j}
    (p : Gap f b) (hl : p.before ⊥) (hr : ¬p.before ⊤)
    (s : Cochains (𝟭 C) I) (X : Diagram C K) (t : X.edge b ⟶ X.edge b) :
    X.extend (p.left ⊥ hl) b (p.right ⊤ hr) t ≫ s.asHom.app (X.restrict f) =
      s.asHom.app (X.restrict f) ≫ X.extend (p.left ⊥ hl) b (p.right ⊤ hr) t := by
  rw [← p.cross X t (bot_le : (⊥ : I) ≤ ⊤) hl hr]
  exact s.asHom.naturality (p.hom X t)

/-- Two-commutativity for one operation supported between successive arguments of
the other, including repeated vertices on either side. -/
theorem act_gap_commute {f : I →o K} {g : J →o K}
    (p : Gap f (g.monotone (bot_le : (⊥ : J) ≤ ⊤))) (hl : p.before ⊥) (hr : ¬p.before ⊤)
    (s : Cochains (𝟭 C) I) (t : Cochains (𝟭 C) J) : Commute (act f s) (act g t) := by
  apply cochain_ext
  intro X
  rw [End.mul_asHom, End.mul_asHom, NatTrans.comp_app, NatTrans.comp_app, act_id_app, act_id_app]
  have e := X.extend_extend (bot_le : ⊥ ≤ f ⊥) (p.left ⊥ hl)
    (g.monotone (bot_le : (⊥ : J) ≤ ⊤)) (p.right ⊤ hr) le_top (t.asHom.app (X.restrict g))
  rw [← e, ← X.extend_comp, ← X.extend_comp, gap_naturality p hl hr]

end CatLib.TensorNerve
