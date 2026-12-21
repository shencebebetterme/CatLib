/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:12:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Base

/-! # The quotient by right source minus right target -/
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
namespace Base
variable (w : Base c)
local notation "G" => regular B
local notation "I" => 𝟙_ (ModuleCat B)

def π : G ⟶ I := elementEquiv _ (w.unit 1)

theorem relation (a : R) :
    (regularEnd B (op (c.l a))).asHom ≫ w.π =
      (regularEnd B (op (c.r a))).asHom ≫ w.π := by
  rw [π,regularEnd_comp,regularEnd_comp,← w.unit_left,← w.unit_right,mul_one,one_mul]

theorem quotient_unit {X : ModuleCat.{u} B} (f : G ⟶ X)
    (h : ∀ a : R, (regularEnd B (op (c.l a))).asHom ≫ f =
      (regularEnd B (op (c.r a))).asHom ≫ f) :
    ∃! g : I ⟶ X, w.π ≫ g = f := by
  obtain ⟨x,rfl⟩ := (elementEquiv X).surjective f
  simp only [regularEnd_comp,(elementEquiv X).injective.eq_iff] at h
  let g : I →ₗ[B] X := {
    toFun u := c.l (w.unit.symm u) • x
    map_add' u v := by rw [map_add,map_add,add_smul]
    map_smul' b u := by
      change c.l (w.unit.symm (b • u)) • x = b • (c.l (w.unit.symm u) • x)
      induction b using c.induction with
      | add a b ha hb => rw [add_smul,map_add,map_add,add_smul,ha,hb,add_smul]
      | pure a b =>
        obtain ⟨r,rfl⟩ := w.unit.surjective u
        rw [mul_smul,← w.unit_right,← w.unit_left,AddEquiv.symm_apply_apply,
          AddEquiv.symm_apply_apply,map_mul,map_mul,mul_smul,mul_smul,h,mul_smul,← mul_smul (c.l r),c.commute,mul_smul] }
  refine ⟨ModuleCat.ofHom g,?_,fun d hd => ?_⟩
  · dsimp only
    rw [π,element_post]
    change elementEquiv X (c.l (w.unit.symm (w.unit 1)) • x) = _
    rw [AddEquiv.symm_apply_apply,map_one,one_smul]
  · rw [π,element_post,(elementEquiv X).injective.eq_iff] at hd
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    obtain ⟨a,rfl⟩ := w.unit.surjective u
    change d.hom _ = c.l (w.unit.symm (w.unit a)) • x
    rw [AddEquiv.symm_apply_apply,← hd,← map_smul,← w.unit_left,mul_one]

variable (T : ModuleCat.{u} B ⥤ ModuleCat.{u} B)

theorem quotient_relation (a : R) :
    right c.l T a ≫ T.map w.π = right c.r T a ≫ T.map w.π := by
  rw [right,right,← T.map_comp,← T.map_comp,w.relation]

theorem quotient [T.IsLeftAdjoint] {X : ModuleCat.{u} B} (f : T.obj G ⟶ X)
    (h : ∀ a : R, right c.l T a ≫ f = right c.r T a ≫ f) :
    ∃! g : T.obj I ⟶ X, T.map w.π ≫ g = f := by
  let a := CategoryTheory.Adjunction.ofIsLeftAdjoint T
  obtain ⟨g,e,z⟩ := w.quotient_unit (a.homEquiv _ _ f) (fun i => by
    rw [← a.homEquiv_naturality_left,← a.homEquiv_naturality_left]
    exact congrArg (a.homEquiv _ _) (h i))
  refine ⟨(a.homEquiv _ _).symm g,?_,fun q hq => (Equiv.eq_symm_apply _).mpr (z _ ?_)⟩
  · apply (a.homEquiv _ _).injective
    rw [a.homEquiv_naturality_left,Equiv.apply_symm_apply,e]
  · dsimp only
    rw [← a.homEquiv_naturality_left,hq]

end Base
end CatLib.Bimonad.Balanced
