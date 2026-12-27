/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:19 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryClasses
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.FusionCategory.Unitarity.Spherical.SmallModel
public import CatLib.FusionCategory.Unitarity.Linear.Comparison
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.Modular.PositiveTwist
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse

/-! # Changing the base and universes of a unitary modular extension

A braided equivalence of bases need not respect a dagger. Precomposition is nevertheless
defined on marked unitary extension classes, since only the target must be unitary.
We replace this target by a unitary model in the universes of the new base.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory FusionCenter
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

/-- A model in arbitrary universes with positive monoidal dagger and unitary braiding. -/
theorem IsUnitaryBraidedFusion.exists_model [AdmitsFusion ℂ D] [DaggerCategory D]
    [DaggerLinear D] [IsUnitaryBraidedFusion D] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : BraidedFusionCategory ℂ P)
      (_ : CStarCategory P) (_ : UnitaryMonoidalCategory P),
      Nonempty (LinearBraidedEquivalence ℂ D P) := by
  let := IsUnitaryFusion.admitsCStarNorm D
  let := AdmitsCStarNorm.toCStarCategory D
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := D)).some
  let := AdmitsFusion.withDuals ℂ D
  let := BraidedFusionCategory.ofExisting ℂ D
  let := UnitaryFusionCategory.ofExisting D
  obtain ⟨r,_⟩ := pseudoUnitary_iff_positiveRibbon.mp (Unitary.pseudoUnitary D)
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, F, b, a, l, _, _, _, ⟨U⟩⟩ :=
    FusionCategory.exists_smallModel_isUnitary.{u,v} (IsUnitaryBraidedFusion.isUnitary D)
  let := FusionCategory.ofExisting ℂ P
  let := AdmitsFusion.ofExisting ℂ P
  obtain ⟨d,dl,m⟩ := UnitaryStructure.exists_isUnitaryBraidedFusion U
  let := IsUnitaryFusion.admitsCStarNorm P
  exact ⟨P,inferInstance,BraidedFusionCategory.ofExisting ℂ P,AdmitsCStarNorm.toCStarCategory P,
    m.toUnitaryMonoidalCategory,⟨{ equiv := F.asEquivalence, braided := b, additive := a, linear := l }⟩⟩

/-- A unitary minimal extension, presented using the same universes as the base. -/
def ModularExtension.ofUnitary {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] (i : B ⥤ C) [i.Braided]
    (h : IsMinimalExtension i) : ModularExtension B := by
  let := UnitaryFusionCategory.ofExisting C
  let := h.isFusion
  let := IsUnitaryBraidedFusion.ofExisting C
  let : IsUnitaryModular C := ⟨h.hasTrivialMugerCenter⟩
  exact { carrier := C, ι := i, isMinimalExtension := h }

/-- Replace the target by a unitary model in the universes of the new base. -/
theorem ModularExtension.exists_precomp (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) :
    ∃ V : ModularExtension D, LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  let := U.isFusion
  let := U.daggerCategory
  let := U.daggerLinear
  let := U.isUnitaryModular
  obtain ⟨P, _, _, _, _, ⟨F⟩⟩ :=
    IsUnitaryBraidedFusion.exists_model.{u',v'} (D := U.carrier)
  have h := U.isMinimalExtension.precomp_equivalence e.equiv.functor
  exact ⟨.ofUnitary _ (h.comp_equivalence F.equiv.functor),
    LinearBraidedEquivalence.Over.comp_equivalence _ _⟩

namespace Mext

/-- Pull back marked classes along a braided equivalence of bases. -/
def precomp (e : LinearBraidedEquivalence ℂ D B) : Mext B → Mext D :=
  Quotient.map (fun U => (U.exists_precomp e).choose) (by
    intro U V h
    apply Quotient.exact
    apply mk_eq_iff.mpr
    have h' := mk_eq_iff.mp (Quotient.sound h)
    exact (U.exists_precomp e).choose_spec.symm.trans
      ((h'.precomp e.equiv.functor).trans (V.exists_precomp e).choose_spec))

/-- The new class is uniquely determined by the composite marking. -/
theorem precomp_apply_eq_iff (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) (V : ModularExtension D) :
    precomp e U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  have h := (U.exists_precomp e).choose_spec
  exact (mk_eq_iff (U := (U.exists_precomp e).choose) (V := V)).trans
    ⟨h.trans, h.symm.trans⟩

/-- A monoidal identification of a pair of base changes with the identity suffices
to cancel them on marked classes. -/
theorem precomp_inverse (e : LinearBraidedEquivalence ℂ D B)
    (f : LinearBraidedEquivalence ℂ B D) (u : f.equiv.functor ⋙ e.equiv.functor ≅ 𝟭 B)
    [u.hom.IsMonoidal] (x : Mext B) : precomp f (precomp e x) = x := by
  induction x using Quotient.ind with
  | _ U =>
    obtain ⟨V, h⟩ := U.exists_precomp e
    change precomp f (precomp e U.cls) = U.cls
    rw [(precomp_apply_eq_iff e U V).mpr h]
    apply (precomp_apply_eq_iff f V U).mpr
    refine (h.symm.precomp f.equiv.functor).trans ?_
    let a := (Functor.associator f.equiv.functor e.equiv.functor U.ι).symm ≪≫
      Functor.isoWhiskerRight u U.ι ≪≫ U.ι.leftUnitor
    have : a.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator f.equiv.functor e.equiv.functor U.ι).inv ≫
        Functor.whiskerRight u.hom U.ι ≫ U.ι.leftUnitor.hom))
    exact LinearBraidedEquivalence.Over.of_iso a

/-- Marked unitary extension classes are invariant under braided equivalence of the base,
including equivalences that change the object and morphism universes. -/
def precompEquiv (e : LinearBraidedEquivalence ℂ D B) : Mext B ≃ Mext D where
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

end Mext
end TensorCategory
end CatLib
