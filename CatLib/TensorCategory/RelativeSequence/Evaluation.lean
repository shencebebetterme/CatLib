/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:53:14 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Pairing

/-! # Internal Homs in a relative exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

variable [i.Full] {m n : M} {H : A} (t : ModuleInternalHom A m n H)

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
theorem evaluate_image {Y : B} (hY : i.essImage Y) :
    Function.Bijective (fun f : Y ⟶ i.obj H =>
      (f ⊵ₗ (slice T).obj m) ≫ evaluate i T lin t) := by
  obtain ⟨X,⟨a⟩⟩ := hY
  let e := (a.symm.homCongr (Iso.refl (i.obj H))).trans
    ((Functor.FullyFaithful.ofFullyFaithful i).homEquiv.symm.trans
      ((actingHomEquiv t X).trans ((sliceHom T (X ⊙ₗ m) n).toEquiv.trans
        ((lineator i T lin X m).symm.homCongr (Iso.refl _)))))
  let F := actionRight B ((slice T).obj m)
  let u := e.trans ((F.mapIso a).homCongr (Iso.refl ((slice T).obj n)))
  suffices eq : (fun f : Y ⟶ i.obj H => (f ⊵ₗ (slice T).obj m) ≫ evaluate i T lin t) = ⇑u by
    rw [eq]
    exact u.bijective
  funext f
  let g := i.preimage (a.hom ≫ f ≫ 𝟙 _)
  change F.map f ≫ _ = F.map a.inv ≫
    ((lineator i T lin X m).hom ≫ (sliceHom T _ _ (actingHomEquiv t X g)) ≫ 𝟙 _) ≫ 𝟙 _
  rw [Category.comp_id,Category.comp_id,sliceHom_apply,
    ← evaluate_natural,← Category.assoc]
  change _ = (F.map a.inv ≫ F.map (i.map g)) ≫ _
  rw [← F.map_comp,show i.map g = _ from i.map_preimage _,a.inv_hom_id_assoc,Category.comp_id]

variable (h : Closed i T)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [LinearModuleCategory A M k] in
include h in
/-- Evaluation in the slice represents all B-morphisms. The universal
quotient into A handles injectivity, and normality gives surjectivity. -/
theorem evaluate_bijective (X : B) :
    Function.Bijective (fun f : X ⟶ i.obj H =>
      (f ⊵ₗ (slice T).obj m) ≫ evaluate i T lin t) := by
  let F := actionRight B ((slice T).obj m)
  constructor
  · intro f g eq
    obtain ⟨Y,p,ep,hY,q⟩ := universal_quotient (k := k) (i := i) X
    obtain ⟨f',rfl⟩ := q _ ⟨_,⟨Iso.refl _⟩⟩ f
    obtain ⟨g',rfl⟩ := q _ ⟨_,⟨Iso.refl _⟩⟩ g
    change F.map (p ≫ f') ≫ _ = F.map (p ≫ g') ≫ _ at eq
    rw [F.map_comp,F.map_comp,Category.assoc,Category.assoc] at eq
    exact congrArg (p ≫ ·) ((evaluate_image i T lin t hY).injective ((cancel_epi (F.map p)).mp eq))
  · intro f
    obtain ⟨Y,p,ep,hY,q⟩ := h.quotient X
    obtain ⟨g,hg⟩ := q m n f
    obtain ⟨v,hv⟩ := (evaluate_image i T lin t hY).surjective g
    refine ⟨p ≫ v,?_⟩
    change F.map (p ≫ v) ≫ _ = _
    rw [F.map_comp,Category.assoc]
    exact (congrArg (F.map p ≫ ·) hv).trans hg

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [LinearModuleCategory A M k] in
include h in
theorem contract_bijective (X Y : B) :
    letI := RestrictAction.right i B
    Function.Bijective (fun f : X ⟶ Y ⊗ i.obj H => (pairing i T lin).obj.contract H f t.eval) := by
  let := RestrictAction.right i B
  let e := (tensorLeftHomEquiv X Y (Yᘁ) (i.obj H)).symm.trans
    (Equiv.ofBijective _ (evaluate_bijective i T lin t h _))
  let z := ((actionDualAdjunction N Y (Yᘁ)).homEquiv (X ⊙ₗ (slice T).obj m) ((slice T).obj n)).symm.trans
    ((αₗ (Yᘁ : B) X ((slice T).obj m)).symm.homCongr (Iso.refl _))
  suffices eq : (fun f : X ⟶ Y ⊗ i.obj H => (pairing i T lin).obj.contract H f t.eval) =
      ⇑(e.trans z.symm) by
    rw [eq]
    exact (e.trans z.symm).bijective
  funext f
  apply z.injective
  rw [Equiv.trans_apply e z.symm,z.apply_symm_apply,contract]
  refine Eq.trans ?_ (SubcategoryAction.transpose_contract f (evaluate i T lin t))
  exact congrArg ((αₗ (Yᘁ : B) X ((slice T).obj m)).hom ≫ ·) (Category.comp_id _)

end RelativeSequence
end CatLib
