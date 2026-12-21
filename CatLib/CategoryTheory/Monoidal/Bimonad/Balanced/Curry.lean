/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:08:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Internal

/-! # Internal hom adjunction for a balanced product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Balanced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory ModuleEilenbergWatts
open scoped ModuleCat
universe u v
open scoped TensorProduct
open MulOpposite
variable {k R B : Type u} [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B]
namespace Frame
variable {c : Frame k R B} {M N P X : ModuleCat.{u} B} (q : c.Product M N P)

namespace Product

def curryAdd (f : P ⟶ X) : M →+ c.homs N X where
  toFun x := ⟨f.hom.toAddMonoidHom.comp (q.pair x),by
    intro r y
    change f.hom (q.pair x _) = c.r r • f.hom _
    rw [q.right,map_smul]⟩
  map_zero' := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    change f.hom (q.pair 0 y) = 0
    rw [map_zero,AddMonoidHom.zero_apply,map_zero]
  map_add' x y := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    change f.hom (q.pair (x+y) z) = f.hom (q.pair x z) + f.hom (q.pair y z)
    rw [map_add,AddMonoidHom.add_apply,map_add]

def curry (f : P ⟶ X) : M ⟶ c.internal N X :=
  ModuleCat.ofHom (Y := ModuleCat.of B (c.homs N X)) {
    toAddHom := (q.curryAdd f).toAddHom
    map_smul' := by
      intro b x
      change q.curryAdd f (b • x) = b • q.curryAdd f x
      induction b using c.induction with
      | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
      | pure a b =>
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro y
        change f.hom (q.pair ((c.l a * c.r b) • x) y) =
          (c.act _ (q.curryAdd f x)).val y
        rw [mul_smul,q.left,q.balance,map_smul,act_prod]
        rfl }

def uncurry (g : M ⟶ c.internal N X) : M →+ N →+ X :=
  (c.homs N X).subtype.comp g.hom.toAddMonoidHom

theorem uncurry_prod (g : M ⟶ c.internal N X) (a b : R) (x : M) (y : N) :
    uncurry g ((c.l a * c.r b) • x) y = c.l a • uncurry g x (c.l b • y) := by
  change (g.hom _ : c.homs N X).val y = _
  rw [map_smul]
  exact c.act_prod a b (g.hom x) y

theorem desc_unique (g : M ⟶ c.internal N X) :
    ∃! f : P ⟶ X, ∀ x y, f.hom (q.pair x y) = uncurry g x y := by
  apply q.desc X (uncurry g)
  · intro a x y
    simpa only [map_one,r_one,mul_one,one_smul] using uncurry_prod g a 1 x y
  · intro a x y
    exact (g.hom x : c.homs N X).property a y
  · intro a x y
    simpa only [map_one,one_mul,one_smul] using uncurry_prod g 1 a x y

def equiv (X : ModuleCat.{u} B) : (P ⟶ X) ≃ (M ⟶ c.internal N X) where
  toFun := q.curry
  invFun g := (q.desc_unique g).choose
  left_inv f := (q.desc_unique (q.curry f)).unique
    (q.desc_unique (q.curry f)).choose_spec.1 (fun _ _ => rfl)
  right_inv g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact AddMonoidHom.ext ((q.desc_unique g).choose_spec.1 x)

end Product

theorem closed (T : ModuleCat.{u} B ⥤ ModuleCat.{u} B)
    (p : ∀ M, c.Product M N (T.obj M))
    (h : ∀ {M M'} (f : M ⟶ M') x y, (T.map f).hom ((p M).pair x y) =
      (p M').pair (f.hom x) y) : T.IsLeftAdjoint := by
  let e := fun M X => (p M).equiv X
  have w : ∀ M M' X (f : M ⟶ M') (g : T.obj M' ⟶ X), e M X (T.map f ≫ g) = f ≫ e M' X g := by
    intro M M' X f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact AddMonoidHom.ext fun y => congrArg g.hom (h f x y)
  exact ⟨_,⟨CategoryTheory.Adjunction.adjunctionOfEquivRight e w⟩⟩

end Frame
end CatLib.Bimonad.Balanced
