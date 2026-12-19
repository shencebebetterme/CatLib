/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:57:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.EquivariantPrecomposition
public import CatLib.TensorCategory.RelativeSequence.TranslationFamily
public import CatLib.TensorCategory.RelativeSequence.ExteriorModel

/-! # The monoidal action of the second dual factor -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {E : Type*} [Category.{v} E] [FiniteTensorCategory k E]
    (d : DualModel k B W E)
    {L Q U : Type*} [Category.{v} L] [Category.{v} Q] [Category.{v} U]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (a : DualModel k A M Q)

local notation "R" => RightExactModuleFunctor A M W k

include a in
/-- The dual action carries a strong monoidal family of commuting
translations. On the tensor model these are precomposition by Q. -/
theorem dualTranslations_joint (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ JointTranslations E S ∧
      letI := RestrictAction.action i W
      (∀ (Y : E) (x z : L),
        Nonempty ((h.inclusion.obj x).obj.comp
          (RestrictAction.restrict i (d.equiv.functor.obj Y).unmop.obj) ≅
          (h.inclusion.obj z).obj) → Nonempty (Y ⊙ₗ (slice S).obj x ≅ (slice S).obj z)) ∧
      letI := d.monoidal
      letI := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
      ∃ e : U ≌ R, Nonempty (e.functor.LeftLinear E) ∧
        Nonempty (slice S ⋙ e.functor ≅ h.inclusion) := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let := a.linear
  let := a.monoidal
  let G := a.equiv.trans (unmopEquiv _)
  let : G.functor.Linear k := inferInstanceAs ((a.equiv.functor ⋙ unmopFunctor _).Linear k)
  obtain ⟨e,lin,⟨φ⟩⟩ := h.comparison G S ex
  let t (x : L) : e.functor.obj ((slice S).obj x) ≅ h.inclusion.obj x :=
    φ.app (𝟙_ Q,x) ≪≫ (postcompose M (h.inclusion.obj x)).mapIso
      ((unmopFunctor _).mapIso (Functor.Monoidal.εIso a.equiv.functor).symm) ≪≫
      ObjectProperty.isoMk _ (ModuleFunctor.idComp (h.inclusion.obj x).obj)
  let F := (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget
  let := RightExactModuleFunctor.abelian k A M W
  let := RightExactModuleFunctor.finiteAbelian k A M W
  let := d.monoidal
  let D := d.equiv.functor ⋙ dualTensorFunctor k i W
  let := RestrictAction.action D R
  let := DualModel.mixed i d ex ew
  let := LinearAction.along E e
  let := LinearAction.linearAlong E e k
  let t' : slice S ⋙ e.functor ≅ h.inclusion := by
    refine NatIso.ofComponents t ?_
    intro x y f
    have e₀ := φ.hom.naturality (𝟙 (𝟙_ Q) ×ₘ f)
    change e.functor.map ((slice S).map f) ≫ _ =
      _ ≫ (h.exterior G).map (𝟙 (𝟙_ Q) ×ₘ f) at e₀
    change e.functor.map ((slice S).map f) ≫ _ = _
    unfold t
    simp only [Iso.trans_hom,Iso.app_hom,Category.assoc]
    erw [← Category.assoc,e₀,Category.assoc]
    congr 1
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let g := ((Functor.Monoidal.εIso a.equiv.functor).inv.unmop).hom.hom.app m
    change ((h.exterior G).map (𝟙 (𝟙_ Q) ×ₘ f)).hom.hom.app m ≫
      ((h.inclusion.obj y).obj.toFunctor.map g ≫ 𝟙 _) =
      (h.inclusion.obj x).obj.toFunctor.map g ≫ 𝟙 _ ≫ (h.inclusion.map f).hom.hom.app m
    erw [Category.comp_id,Category.id_comp,h.exterior_map,CategoryTheory.Functor.map_id]
    exact ((h.inclusion.map f).hom.hom.naturality g).symm
  refine ⟨inferInstance,inferInstance,
    ⟨e,fun x => ⟨F.mapIso (t x).symm⟩,fun X x => ⟨LinearAction.alongIso E e X _⟩⟩,?_,?_,e,⟨LinearAction.alongLinear E e⟩,⟨t'⟩⟩
  case refine_2 =>
    intro Y x z v
    exact ⟨e.functor.preimageIso (LinearAction.alongIso E e Y _ ≪≫
      (actionLeft R Y).mapIso (t x) ≪≫
      (show Y ⊙ₗ h.inclusion.obj x ≅ h.inclusion.obj z from ObjectProperty.isoMk _ v.some)
      ≪≫ (t z).symm)⟩
  let P := a.equiv.functor ⋙ MixedRankOne.translations k A M W ⋙
    RestrictAction.restriction D R R
  exact JointTranslations.along S e P (translationFamilyIso P t' ≪≫ φ.symm)

include a in
theorem dualTranslations_model (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ Translations E S ∧
      letI := RestrictAction.action i W
      (∀ (Y : E) (x z : L),
        Nonempty ((h.inclusion.obj x).obj.comp
          (RestrictAction.restrict i (d.equiv.functor.obj Y).unmop.obj) ≅
          (h.inclusion.obj z).obj) → Nonempty (Y ⊙ₗ (slice S).obj x ≅ (slice S).obj z)) ∧
      letI := d.monoidal
      letI := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
      ∃ e : U ≌ R, Nonempty (e.functor.LeftLinear E) ∧
        Nonempty (slice S ⋙ e.functor ≅ h.inclusion) := by
  obtain ⟨act,lin,res,tr,m⟩ := dualTranslations_joint i d V S a ex ew h
  exact ⟨act,lin,res,tr.weak S,m⟩

include a in
/-- The dual action carries a strong monoidal family of commuting
translations. On the tensor model these are precomposition by Q. -/
theorem dualTranslations_slice (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ Translations E S ∧
      letI := RestrictAction.action i W
      ∀ (Y : E) (x z : L),
        Nonempty ((h.inclusion.obj x).obj.comp
          (RestrictAction.restrict i (d.equiv.functor.obj Y).unmop.obj) ≅
          (h.inclusion.obj z).obj) → Nonempty (Y ⊙ₗ (slice S).obj x ≅ (slice S).obj z) := by
  obtain ⟨act,lin,res,tr,s,_⟩ := dualTranslations_model i d V S a ex ew h
  exact ⟨act,lin,res,tr,s⟩

include a in
/-- The dual action carries a strong monoidal family of commuting
translations. On the tensor model these are precomposition by Q. -/
theorem dualTranslations (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧ Translations E S := by
  obtain ⟨act,lin,res,tr,_⟩ := dualTranslations_slice i d V S a ex ew h
  exact ⟨act,lin,res,tr⟩

end CatLib.RelativeSequence
