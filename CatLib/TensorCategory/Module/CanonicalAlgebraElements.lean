/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:34:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalCompositionElements
public import CatLib.TensorCategory.Module.ActionDualAdjunction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Matrix coefficients of an internal endomorphism algebra (EGNO 7.21.5)

If two translates of a module object are isomorphic, the isomorphism and
the adjoint of its inverse give generalized elements of the internal Homs.
Their two composites are the evaluation and the unit after coevaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [Category* E] [MonoidalCategory E] [Category* M] [MonoidalLeftAction E M]
  {m n : M} {A B U V X Y Z T : E}
  (h : ModuleInternalHom E m m A) (a : ModuleInternalHom E m n U)
  (b : ModuleInternalHom E n m V) (c : ModuleInternalHom E n n B)

/-- The element of degree X corresponding to a chosen orbit isomorphism. -/
def forward (e : X ⊙ₗ m ≅ n) : X ⟶ U := a.homEquiv.symm e.hom

/-- Its inverse, viewed as an element of the dual degree. -/
def backward (Y : E) [ExactPairing X Y] (e : X ⊙ₗ m ≅ n) : Y ⟶ V :=
  b.homEquiv.symm (((actionDualAdjunction M X Y).homEquiv n m).symm e.inv)

private theorem hom_pre {m n : M} {U X Y : E} (a : ModuleInternalHom E m n U)
    (f : X ⟶ Y) (g : Y ⟶ U) :
    a.homEquiv (f ≫ g) = f ⊵ₗ m ≫ a.homEquiv g := by
  have ev {T : E} (u : T ⟶ U) : a.homEquiv u = u ⊵ₗ m ≫ a.eval := a.homEquiv_eq u
  rw [ev (f ≫ g), ev g, comp_actionHomLeft, Category.assoc]

variable [ExactPairing X Y] (e : X ⊙ₗ m ≅ n)

/-- Composing a coefficient with its dual recovers the original evaluation. -/
theorem backward_forward :
    (backward b Y e ⊗ₘ forward a e) ≫ composition b a h = ε_ X Y ≫ identity h := by
  apply h.homEquiv.injective
  rw [homEquiv_composition, hom_pre]
  unfold forward backward identity
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let d := actionDualAdjunction M X Y
  have eq : Y ⊴ₗ e.hom ≫ (d.homEquiv n m).symm e.inv = d.counit.app m := by
    change (actionLeft M Y).map e.hom ≫ _ = _
    rw [← d.homEquiv_naturality_left_symm, e.hom_inv_id]
    exact d.homEquiv_symm_id m
  rw [eq]
  exact Iso.hom_inv_id_assoc (αₗ Y X m) _

/-- In the opposite order coevaluation closes the coefficients to the identity. -/
theorem forward_backward :
    η_ X Y ≫ (forward a e ⊗ₘ backward b Y e) ≫ composition a b c = identity c := by
  apply c.homEquiv.injective
  rw [hom_pre, homEquiv_composition]
  unfold forward backward identity
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let d := actionDualAdjunction M X Y
  apply (cancel_epi (λₗ[E] n).inv).mp
  rw [Iso.inv_hom_id]
  have eq := (d.homEquiv n m).apply_symm_apply e.inv
  change ((λₗ[E] n).inv ≫ η_ X Y ⊵ₗ n ≫ (αₗ X Y n).hom) ≫
    X ⊴ₗ ((d.homEquiv n m).symm e.inv) = e.inv at eq
  simp only [Category.assoc] at eq
  simpa only [Category.assoc] using (eq =≫ e.hom).trans e.inv_hom_id


/-- The matrix coefficient corresponding to two translates of the same object. -/
def coefficient (Y : E) [ExactPairing X Y] (e : X ⊙ₗ m ≅ n) (f : Z ⊙ₗ m ≅ n) : Y ⊗ Z ⟶ A :=
  (backward b Y e ⊗ₘ forward a f) ≫ composition b a h

/-- Reassociate a product of four generalized elements so that the middle
two may be contracted first. -/
private theorem assoc_four :
    (composition b a h ⊗ₘ composition b a h) ≫ composition h h h =
      (α_ V U (V ⊗ U)).hom ≫ V ◁ (α_ U V U).inv ≫
        V ◁ (composition a b c ▷ U) ≫ V ◁ composition c a a ≫ composition b a h := by
  have inner : U ◁ composition b a h ≫ composition a h a =
      (α_ U V U).inv ≫ composition a b c ▷ U ≫ composition c a a := by
    rw [comp_assoc a b a c h a, Iso.inv_hom_id_assoc]
  rw [tensorHom_def', Category.assoc, comp_assoc b a h h a h,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    inner]
  simp only [whiskerLeft_comp, Category.assoc]

omit [ExactPairing X Y] in
private theorem tensor_cup [ExactPairing Y X] [ExactPairing Z T]
    (l : Y ⟶ V) (r : X ⟶ U) (s : Z ⟶ U) (t : T ⟶ V) :
    η_ (Y ⊗ Z) (T ⊗ X) ≫ ((l ⊗ₘ s) ⊗ₘ (t ⊗ₘ r)) =
      (η_ Y X ≫ (l ⊗ₘ r)) ⊗≫ (V ◁ (η_ Z T ≫ (s ⊗ₘ t))) ▷ U ⊗≫
        𝟙 ((V ⊗ U) ⊗ (V ⊗ U)) := by
  rw [ExactPairing.tensor_coevaluation]
  calc
    _ = η_ Y X ⊗≫ (Y ◁ η_ Z T) ▷ X ⊗≫ (l ⊗ₘ ((s ⊗ₘ t) ⊗ₘ r)) ⊗≫ 𝟙 _ := by monoidal
    _ = η_ Y X ⊗≫ (Y ◁ η_ Z T ≫ l ▷ (Z ⊗ T)) ▷ X ⊗≫
        V ◁ ((s ⊗ₘ t) ⊗ₘ r) ⊗≫ 𝟙 _ := by rw [tensorHom_def l]; monoidal
    _ = η_ Y X ⊗≫ l ▷ X ⊗≫ V ◁ (η_ Z T ▷ X ≫ (Z ⊗ T) ◁ r) ⊗≫
        V ◁ ((s ⊗ₘ t) ▷ U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, tensorHom_def' (s ⊗ₘ t) r]; monoidal
    _ = _ := by rw [← whisker_exchange, tensorHom_def l r]; monoidal

include c in
/-- Contracting the two middle factors leaves the exterior pairing.
The statement has no linearity or semisimplicity assumptions. -/
theorem coefficient_product [ExactPairing Y X] [ExactPairing Z T] (f : Z ⊙ₗ m ≅ n) :
    η_ (Y ⊗ Z) (T ⊗ X) ≫
      (coefficient h a b Y e f ⊗ₘ coefficient h a b T f e) ≫ composition h h h =
        (η_ Y X ≫ ε_ X Y) ≫ identity h := by
  let l := backward b Y e
  let r := forward a e
  let s := forward a f
  let t := backward b T f
  have mid : η_ Z T ≫ (s ⊗ₘ t) ≫ composition a b c = identity c := forward_backward a b c f
  have out : (l ⊗ₘ r) ≫ composition b a h = ε_ X Y ≫ identity h := backward_forward h a b e
  unfold coefficient
  rw [← tensorHom_comp_tensorHom, Category.assoc, assoc_four h a b c,
    ← Category.assoc, tensor_cup]
  calc
    _ = (η_ Y X ≫ (l ⊗ₘ r)) ⊗≫ V ◁ ((η_ Z T ≫ (s ⊗ₘ t) ≫ composition a b c) ▷ U) ⊗≫
        V ◁ composition c a a ⊗≫ composition b a h := by
      dsimp only [s, t, l, r]
      monoidal
    _ = η_ Y X ⊗≫ (l ⊗ₘ r) ⊗≫ V ◁ (identity c ▷ U ≫ composition c a a) ⊗≫
        composition b a h := by
      rw [mid]
      monoidal
    _ = η_ Y X ≫ (l ⊗ₘ r) ≫ composition b a h := by rw [identity_comp]; monoidal
    _ = _ := by rw [out, Category.assoc]

end CatLib.CanonicalAlgebra
