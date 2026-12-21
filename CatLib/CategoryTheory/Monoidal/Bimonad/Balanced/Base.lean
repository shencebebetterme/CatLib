/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:12:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Curry

/-! # Tensor products and the unit in bimodule coordinates -/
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
variable {c : Frame k R B} [MonoidalCategory (ModuleCat.{u} B)]

/-- Coordinates for the usual monoidal structure on bimodules. -/
structure Base (c : Frame k R B) where
  prod : ∀ M N : ModuleCat.{u} B, c.Product M N (M ⊗ N)
  natural {M N M' N' : ModuleCat.{u} B} (f : M ⟶ M') (g : N ⟶ N') (x : M) (y : N) :
    (f ⊗ₘ g).hom ((prod M N).pair x y) = (prod M' N').pair (f.hom x) (g.hom y)
  unit : R ≃+ (𝟙_ (ModuleCat.{u} B))
  unit_left (a x : R) : unit (a*x) = c.l a • unit x
  unit_right (a x : R) : unit (x*a) = c.r a • unit x
  left_one (M : ModuleCat.{u} B) (x : M) : (λ_ M).hom.hom ((prod _ M).pair (unit 1) x) = x
  right_one (M : ModuleCat.{u} B) (x : M) : (ρ_ M).hom.hom ((prod M _).pair x (unit 1)) = x

namespace Base
variable (w : Base c)

include w in
theorem closed_right (N : ModuleCat.{u} B) : (tensorRight N).IsLeftAdjoint := by
  apply Frame.closed _ (fun M => w.prod M N)
  intro M M' f x y
  have e := w.natural f (𝟙 N) x y
  rw [tensorHom_id] at e
  exact e

include w in
theorem closed_left (N : ModuleCat.{u} B) : (tensorLeft N).IsLeftAdjoint := by
  apply Frame.closed _ (fun M => (w.prod N M).flip)
  intro M M' f x y
  have e := w.natural (𝟙 N) f y x
  rw [id_tensorHom] at e
  exact e

include w in
theorem tests (T : Monad (ModuleCat.{u} B)) [IsBimonad T] [T.toFunctor.IsLeftAdjoint] :
    (LeftFusionInvertible T ↔ IsIso (leftFusion T (regular B) (regular B))) ∧
    (RightFusionInvertible T ↔ IsIso (rightFusion T (regular B) (regular B))) ∧
    (LeftPreHopf T ↔ IsIso (leftFusion T (𝟙_ _) (regular B))) ∧
    (RightPreHopf T ↔ IsIso (rightFusion T (regular B) (𝟙_ _))) := by
  let := w.closed_right
  let := w.closed_left
  exact Fibre.module_tests T

omit [MonoidalCategory (ModuleCat.{u} B)] in
theorem free_iso {M N : ModuleCat.{u} B} (e : N ≅ M) (j : M →+ N)
    (h : ∀ x, e.hom.hom (j x) = x) : FreeOver (id : B → B) j := by
  have a (x : M) : j x = e.inv.hom x := by
    conv => rhs; rw [← h x]
    simp
  constructor
  · intro i x
    rw [a,a,map_smul]
  intro X g b
  let v : M ⟶ X := ModuleCat.ofHom ({ g with map_smul' := b } : M →ₗ[B] X)
  refine ⟨e.hom ≫ v,fun x => ?_,fun f hf => ?_⟩
  · rw [ModuleCat.comp_apply,h]
    rfl
  · rw [← Iso.inv_comp_eq]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => by rw [ModuleCat.comp_apply,← a,hf]; rfl)

theorem free_left (M : ModuleCat.{u} B) :
    FreeOver (id : B → B) ((w.prod _ M).pair (w.unit 1)) :=
  free_iso (λ_ M) _ (w.left_one M)

theorem free_right (M : ModuleCat.{u} B) :
    FreeOver (id : B → B) ((w.prod M _).pair.flip (w.unit 1)) :=
  free_iso (ρ_ M) _ (w.right_one M)

end Base
end CatLib.Bimonad.Balanced
