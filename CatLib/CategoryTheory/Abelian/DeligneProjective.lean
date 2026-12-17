/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:33:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneHomTensor
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda

/-! # Projective objects of the Deligne product (EGNO 1.11.2)

Lift the two-variable representable for a projective pair to a right exact
functor on the Deligne product. Given an epimorphism onto the exterior pair,
lift the tensor of the identity arrows through this functor. Restricted Yoneda
on projectives turns this element into a section of the epimorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]

namespace DeligneTensorProduct

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)

variable (P : C) (Q : D) [Projective P] [Projective Q]
local notation "F" => T.lift (homTensor k P Q)
local notation "α" => T.liftIso (homTensor k P Q)

/-- Postcomposition on each pure pair, preceded by the given test arrow. -/
def homTensorTest {R : E} [Projective R] (f : R ⟶ (J).obj (P, Q)) :
    (homTensor k P Q).obj ⟶ J ⋙ (projectiveHom k R).obj where
  app X := ModuleCat.ofHom ((Linear.leftComp k _ f).comp (T.tensor.mapTensor P X.1 Q X.2))
  naturality := by
    intro X Y a
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (g : P ⟶ X.1) (h : Q ⟶ X.2) => ?_)
    change f ≫ T.tensor.mapTensor P Y.1 Q Y.2 ((g ≫ a.1) ⊗ₜ[k] (h ≫ a.2)) =
      (f ≫ T.tensor.mapTensor P X.1 Q X.2 (g ⊗ₜ[k] h)) ≫ (J).map a
    rw [RightExactBilinearFunctor.mapTensor_tmul, RightExactBilinearFunctor.mapTensor_tmul,
      Category.assoc, ← Functor.map_comp]
    rfl

/-- The universal property extends a test arrow on the exterior pair. -/
def extendTest {R : E} [Projective R] (f : R ⟶ (J).obj (P, Q)) :
    (F).obj ⟶ (projectiveHom k R).obj :=
  (T.existsUnique_natTrans (G := F) (H := projectiveHom k R)
    ((α).hom ≫ T.homTensorTest P Q f)).choose

theorem extendTest_restrict {R : E} [Projective R] (f : R ⟶ (J).obj (P, Q)) :
    Functor.whiskerLeft J (T.extendTest P Q f) = (α).hom ≫ T.homTensorTest P Q f :=
  (T.existsUnique_natTrans (G := F) (H := projectiveHom k R)
    ((α).hom ≫ T.homTensorTest P Q f)).choose_spec.1

/-- Changing the projective test object acts by precomposition. -/
theorem extendTest_precomp {R S : E} [Projective R] [Projective S] (a : R ⟶ S)
    (f : S ⟶ (J).obj (P, Q)) :
    T.extendTest P Q (a ≫ f) = T.extendTest P Q f ≫ (linearCoyoneda k E).map a.op := by
  apply (T.existsUnique_natTrans (G := F) (H := projectiveHom k R)
    ((α).hom ≫ T.homTensorTest P Q (a ≫ f))).unique (T.extendTest_restrict P Q _)
  rw [Functor.whiskerLeft_comp, extendTest_restrict, Category.assoc]
  congr 1
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun t => (Category.assoc a f (T.tensor.mapTensor P X.1 Q X.2 t)).symm

/-- On the tensor of identity arrows, the extension returns its test arrow. -/
theorem extendTest_identity {R : E} [Projective R] (f : R ⟶ (J).obj (P, Q)) :
    ((T.extendTest P Q f).app ((J).obj (P, Q))).hom
      (((α).inv.app (P, Q)).hom (𝟙 P ⊗ₜ[k] 𝟙 Q)) = f := by
  have h := congrArg (fun b => NatTrans.app b (P, Q)) (T.extendTest_restrict P Q f)
  change (T.extendTest P Q f).app _ = (α).hom.app (P, Q) ≫ _ at h
  rw [h]
  have hl := (α).inv_hom_id_app (P, Q)
  have h' := congrArg (fun a => (ModuleCat.Hom.hom a) (𝟙 P ⊗ₜ[k] 𝟙 Q)) hl
  change ((α).hom.app (P, Q)).hom (((α).inv.app (P, Q)).hom _) = _ at h'
  change f ≫ T.tensor.mapTensor P P Q Q (((α).hom.app (P, Q)).hom
      (((α).inv.app (P, Q)).hom (𝟙 P ⊗ₜ[k] 𝟙 Q))) = f
  rw [h']
  change f ≫ T.tensor.mapTensor P P Q Q (𝟙 P ⊗ₜ[k] 𝟙 Q) = f
  rw [RightExactBilinearFunctor.mapTensor_tmul, show 𝟙 P ×ₘ 𝟙 Q = 𝟙 (P, Q) from rfl,
    (J).map_id, Category.comp_id]

variable [EnoughProjectives E]

/-- Every epimorphism onto the exterior product of projectives splits. -/
theorem splitEpi_exterior {Y : E} (p : Y ⟶ (J).obj (P, Q)) [Epi p] : IsSplitEpi p := by
  let : PreservesFiniteColimits (F).obj := (F).property.1
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((F).obj.map p)).mp inferInstance
    (((α).inv.app (P, Q)).hom (𝟙 P ⊗ₜ[k] 𝟙 Q))
  let lift (R : E) [Projective R] (f : R ⟶ (J).obj (P, Q)) : R ⟶ Y :=
    ((T.extendTest P Q f).app Y).hom z
  have natural (R S : E) [Projective R] [Projective S] (a : R ⟶ S) (b : S ⟶ (J).obj (P, Q)) :
      lift R (a ≫ b) = a ≫ lift S b := by
    change ((T.extendTest P Q (a ≫ b)).app Y).hom z = _
    rw [extendTest_precomp]
    rfl
  obtain ⟨s, hs⟩ := exists_hom_of_projective_yoneda (fun R _ => lift R) natural
  refine IsSplitEpi.mk' ⟨s, ?_⟩
  let π := Projective.π ((J).obj (P, Q))
  apply (cancel_epi π).mp
  rw [← Category.assoc, ← hs, Category.comp_id]
  have n := congrArg (fun g => (ModuleCat.Hom.hom g) z) ((T.extendTest P Q π).naturality p)
  change ((T.extendTest P Q π).app _).hom (((F).obj.map p).hom z) = lift _ π ≫ p at n
  rw [hz, extendTest_identity] at n
  exact n.symm

/-- An exterior product of projectives is projective. -/
theorem projective : Projective ((J).obj (P, Q)) := by
  let p := Projective.π ((J).obj (P, Q))
  let := T.splitEpi_exterior P Q p
  let r : Retract ((J).obj (P, Q)) (Projective.over ((J).obj (P, Q))) :=
    ⟨section_ p, p, IsSplitEpi.id p⟩
  exact r.projective

/-- On a projective pair the canonical map on Hom spaces is a bijection.
The inverse evaluates the lifted representable at the tensor of identities. -/
theorem mapTensor_bijective_of_projective (X : C) (Y : D) :
    Function.Bijective (T.tensor.mapTensor P X Q Y) := by
  let : Projective ((J).obj (P, Q)) := T.projective P Q
  let : PreservesFiniteColimits (F).obj := (F).property.1
  let : (F).obj.Linear k := (F).property.2
  let : (F).obj.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F).obj
    exact Functor.additive_of_preservesBinaryBiproducts _
  let u := ((α).inv.app (P, Q)).hom (𝟙 P ⊗ₜ[k] 𝟙 Q)
  let extract (d : (J).obj (P, Q) ⟶ (J).obj (X, Y)) :=
    ((α).hom.app (X, Y)).hom (((F).obj.map d).hom u)
  have hinv (z : (P ⟶ X) ⊗[k] (Q ⟶ Y)) :
      extract (T.tensor.mapTensor P X Q Y z) = z := by
    induction z with
    | add z t hz ht =>
      rw [map_add]
      unfold extract at *
      rw [Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, map_add, hz, ht]
    | tmul f g =>
      rw [RightExactBilinearFunctor.mapTensor_tmul]
      have h := congrArg (fun a => (ModuleCat.Hom.hom a) u)
        ((α).hom.naturality (f ×ₘ g))
      have hu : ((α).hom.app (P, Q)).hom u = 𝟙 P ⊗ₜ[k] 𝟙 Q :=
        congrArg (fun a => (ModuleCat.Hom.hom a) (𝟙 P ⊗ₜ[k] 𝟙 Q)) ((α).inv_hom_id_app (P, Q))
      change extract ((J).map (f ×ₘ g)) =
        ((homTensor k P Q).obj.map (f ×ₘ g)).hom (((α).hom.app (P, Q)).hom u) at h
      rw [h, hu]
      change (𝟙 P ≫ f) ⊗ₜ[k] (𝟙 Q ≫ g) = _
      rw [Category.id_comp, Category.id_comp]
  refine ⟨Function.LeftInverse.injective (g := extract) hinv, fun d => ⟨extract d, ?_⟩⟩
  let id := 𝟙 ((J).obj (P, Q))
  have n := congrArg (fun a => (ModuleCat.Hom.hom a) u) ((T.extendTest P Q id).naturality d)
  change ((T.extendTest P Q id).app _).hom (((F).obj.map d).hom u) =
    ((T.extendTest P Q id).app _).hom u ≫ d at n
  have h := congrArg (fun b => NatTrans.app b (X, Y)) (T.extendTest_restrict P Q id)
  change (T.extendTest P Q id).app _ = (α).hom.app (X, Y) ≫ _ at h
  rw [h, show ((T.extendTest P Q id).app _).hom u = id from T.extendTest_identity P Q id] at n
  change (𝟙 _ ≫ T.tensor.mapTensor P X Q Y (extract d)) = 𝟙 _ ≫ d at n
  simpa only [Category.id_comp] using n

end DeligneTensorProduct
end CatLib
