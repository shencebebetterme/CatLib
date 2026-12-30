/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:34:16 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.Model
public import CatLib.FusionCategory.MugerCenterEmbedding
public import CatLib.TensorCategory.CentralizerFunctor

/-! # Pullback of marked minimal extensions

Braided equivalences act contravariantly on the quotient by equivalence
over the base. The target may be resized in both universes. The induced
map depends only on the monoidal isomorphism class of the equivalence.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u v u' v'

/-- Precomposition preserves a comparison over the marked base. -/
theorem LinearBraidedEquivalence.Over.precomp
    {k : Type*} [CommSemiring k] {B D M N : Type*}
    [Category* B] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory M] [MonoidalCategory N]
    [BraidedCategory B] [BraidedCategory D] [BraidedCategory M] [BraidedCategory N]
    [Preadditive M] [Preadditive N] [Linear k M] [Linear k N]
    {i : B ⥤ M} [i.Braided]
    {j : B ⥤ N} [j.Braided] (h : Over k i j) (F : D ⥤ B) [F.Braided] :
    Over k (F ⋙ i) (F ⋙ j) := by
  obtain ⟨e, a, ha⟩ := h
  exact ⟨e, Functor.associator F i _ ≪≫ Functor.isoWhiskerLeft F a,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator F i _).hom ≫
      Functor.whiskerLeft F a.hom))⟩

/-- Transport the marking of the Müger center across an equivalence of ambient categories. -/
def MugerCenterEmbedding.postcomposeEquivalence {k E B D : Type*} [Field k]
    [Category* E] [Category* B] [Category* D]
    [MonoidalCategory E] [MonoidalCategory B] [MonoidalCategory D]
    [BraidedCategory E] [BraidedCategory B] [BraidedCategory D]
    [Preadditive E] [Preadditive B] [Preadditive D] [Linear k E] [Linear k B] [Linear k D]
    (s : MugerCenterEmbedding k E B) (e : LinearBraidedEquivalence k B D) :
    MugerCenterEmbedding k E D where
  F := s.F ⋙ e.equiv.functor
  ff := s.ff.comp e.equiv.fullyFaithfulFunctor
  transparent W := by
    let F := e.equiv.functor
    rw [← mugerCenter_iff]
    constructor
    · rintro ⟨X,⟨t⟩⟩
      exact (mugerCenter D).prop_of_iso t (TensorCategory.mugerCenter_map_of_essSurj F
        (s.essImage_eq ▸ s.F.obj_mem_essImage X))
    · intro h
      let t := F.objObjPreimageIso W
      have hv := TensorCategory.mugerCenter_of_map F ((mugerCenter D).prop_of_iso t.symm h)
      rw [← s.essImage_eq] at hv
      obtain ⟨X,⟨v⟩⟩ := hv
      exact ⟨X,⟨F.mapIso v ≪≫ t⟩⟩

namespace TensorCategory

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D]

/-- Precomposition by a braided equivalence preserves minimality. -/
theorem IsMinimalExtension.precomp_equivalence
    {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {i : B ⥤ M} [i.Braided]
    (h : IsMinimalExtension i) (F : D ⥤ B) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] : IsMinimalExtension (F ⋙ i) := by
  have := h.full
  have := h.faithful
  have := h.linear
  have := h.additive
  refine ⟨h.isFusion,h.hasTrivialMugerCenter,inferInstance,inferInstance,
    inferInstance,inferInstance,?_⟩
  have hm : (mugerCenter D).map (F ⋙ i) = (mugerCenter B).map i := by
    ext W
    constructor
    · rintro ⟨V,hV,t⟩
      exact ⟨F.obj V,mugerCenter_map_of_essSurj F hV,t⟩
    · rintro ⟨V,hV,⟨t⟩⟩
      let e := F.objObjPreimageIso V
      exact ⟨F.objPreimage V,mugerCenter_of_map F ((mugerCenter B).prop_of_iso e.symm hV),
        ⟨i.mapIso e ≪≫ t⟩⟩
  rw [hm, h.centralizer_map_mugerCenter]
  ext W
  exact ⟨fun ⟨V,⟨t⟩⟩ => ⟨F.objPreimage V,⟨i.mapIso (F.objObjPreimageIso V) ≪≫ t⟩⟩,
    fun ⟨V,t⟩ => ⟨F.obj V,t⟩⟩

/-- Transport a minimal extension across a change of base. The comparison
also identifies the chosen embedding. -/
theorem MinimalExtension.exists_precomp (e : LinearBraidedEquivalence ℂ D B)
    (U : MinimalExtension B) :
    ∃ V : MinimalExtension D, LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  obtain ⟨V,h⟩ := (U.isMinimalExtension.precomp_equivalence e.equiv.functor)
    |>.exists_minimalExtension_isEquivalentExtension
  exact ⟨V,h.symm⟩

namespace MinimalMext

/-- Pull back a marked class to the source of a braided equivalence. -/
def precomp (e : LinearBraidedEquivalence ℂ D B) : MinimalMext B → MinimalMext D :=
  Quotient.map (fun U => (U.exists_precomp e).choose) (by
    intro U V h
    have h' : LinearBraidedEquivalence.Over ℂ U.ι V.ι := h
    exact (U.exists_precomp e).choose_spec.symm.trans
      ((h'.precomp e.equiv.functor).trans (V.exists_precomp e).choose_spec))

/-- Recognition on arbitrary representatives. -/
theorem precomp_apply_eq_iff (e : LinearBraidedEquivalence ℂ D B)
    (U : MinimalExtension B) (V : MinimalExtension D) :
    precomp e U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  have h := (U.exists_precomp e).choose_spec
  exact (mk_eq_iff (M := (U.exists_precomp e).choose) (N := V)).trans
    ⟨h.trans, h.symm.trans⟩

@[simp] theorem precomp_refl (x : MinimalMext B) : precomp .refl x = x := by
  induction x using Quotient.ind with
  | _ U =>
    exact (precomp_apply_eq_iff .refl U U).mpr
      (LinearBraidedEquivalence.Over.of_iso U.ι.leftUnitor)

theorem precomp_congr (e f : LinearBraidedEquivalence ℂ D B)
    (a : e.equiv.functor ≅ f.equiv.functor) [a.hom.IsMonoidal] (x : MinimalMext B) :
    precomp e x = precomp f x := by
  induction x using Quotient.ind with
  | _ U =>
    obtain ⟨V,h⟩ := U.exists_precomp f
    change precomp e U.cls = precomp f U.cls
    rw [(precomp_apply_eq_iff f U V).mpr h]
    have t : (Functor.isoWhiskerRight a U.ι).hom.IsMonoidal :=
      inferInstanceAs (Functor.whiskerRight a.hom U.ι).IsMonoidal
    exact (precomp_apply_eq_iff e U V).mpr
      ((LinearBraidedEquivalence.Over.of_iso (Functor.isoWhiskerRight a U.ι)).trans h)

theorem precomp_trans {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] (e : LinearBraidedEquivalence ℂ D B)
    (f : LinearBraidedEquivalence ℂ C D) (x : MinimalMext B) :
    precomp f (precomp e x) = precomp (f.trans e) x := by
  induction x using Quotient.ind with
  | _ U =>
    obtain ⟨V,h⟩ := U.exists_precomp e
    obtain ⟨W,t⟩ := V.exists_precomp f
    change precomp f (precomp e U.cls) = precomp (f.trans e) U.cls
    rw [(precomp_apply_eq_iff e U V).mpr h, (precomp_apply_eq_iff f V W).mpr t]
    exact ((precomp_apply_eq_iff (f.trans e) U W).mpr
      ((LinearBraidedEquivalence.Over.of_iso
        (Functor.associator f.equiv.functor e.equiv.functor U.ι)).trans
        ((h.precomp f.equiv.functor).trans t))).symm

theorem precomp_inverse (e : LinearBraidedEquivalence ℂ D B)
    (f : LinearBraidedEquivalence ℂ B D) (u : f.equiv.functor ⋙ e.equiv.functor ≅ 𝟭 B)
    [u.hom.IsMonoidal] (x : MinimalMext B) : precomp f (precomp e x) = x := by
  rw [precomp_trans]
  exact (precomp_congr (f.trans e) .refl u x).trans (precomp_refl x)

/-- Marked minimal extension classes are invariant under braided equivalence of the base,
including equivalences that change the object and morphism universes. -/
def precompEquiv (e : LinearBraidedEquivalence ℂ D B) : MinimalMext B ≃ MinimalMext D where
  toFun := precomp e
  invFun := precomp e.symm
  left_inv := by
    let := e.equiv.inverseMonoidal
    have : e.equiv.counitIso.hom.IsMonoidal := inferInstanceAs e.equiv.counit.IsMonoidal
    exact precomp_inverse e e.symm e.equiv.counitIso
  right_inv := by
    let := e.equiv.inverseMonoidal
    have : e.equiv.unitIso.hom.IsMonoidal := inferInstanceAs e.equiv.unit.IsMonoidal
    have : e.equiv.unitIso.symm.hom.IsMonoidal := inferInstanceAs e.equiv.unitIso.inv.IsMonoidal
    exact precomp_inverse e.symm e e.equiv.unitIso.symm

end MinimalMext
end TensorCategory
end CatLib
