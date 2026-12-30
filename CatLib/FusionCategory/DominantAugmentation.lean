/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:24:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InverseComparison
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.MapAugmentation
public import CatLib.FusionCategory.DominantComparison
public import CatLib.FusionCategory.DominantTriangle

/-! # Comparing dominant braided tensor functors by an augmentation

Let F and T be dominant, with a common source, and R be right adjoint
to F. A character of T(R(𝟙)) detects whether T factors through F.
When the targets have equal Frobenius–Perron dimension, this gives a
linear braided equivalence over the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- A monoidal factor of two dominant additive linear functors is
an equivalence precisely for targets of equal dimension. Only an
ordinary natural isomorphism over the common source is needed. -/
theorem isEquivalence_factor_iff_globalFPDim (k : Type*) [Field k] [IsAlgClosed k]
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [Preadditive C] [Linear k C] [Limits.HasBinaryBiproducts C]
    [FusionCategory k D] [FusionCategory k B]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {T : C ⥤ B} [T.Additive] [T.Linear k]
    {U : D ⥤ B} [U.Monoidal] (dom : IsDominant F) (q : IsDominant T) (i : F ⋙ U ≅ T) :
    U.IsEquivalence ↔ fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k := by
  let := Functor.additive_of_iso i.symm
  let := Functor.linear_of_iso k i.symm
  let := dom.additive_of_comp (U := U) (IsMultifusionCategory.semisimple k)
  let := dom.linear_of_comp k (U := U) (IsMultifusionCategory.semisimple k)
  exact isEquivalence_iff_globalFPDim_of_dominant k U (q.of_comp_iso i)

/-- Two dominant linear tensor functors from one fusion category have
targets of equal dimension exactly when the right adjoints have
equidimensional images of the tensor units. -/
theorem globalFPDim_eq_iff_induced (k : Type*) [Field k] [IsAlgClosed k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k P]
    {F : C ⥤ D} [F.Monoidal] [F.Linear k] {R : D ⥤ C}
    {T : C ⥤ P} [T.Monoidal] [T.Linear k] {S : P ⥤ C}
    (dom : IsDominant F) (a : F ⊣ R) (q : IsDominant T) (b : T ⊣ S) :
    fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := P) k ↔
      fusionFPDim k (R.obj (𝟙_ D)) = fusionFPDim k (S.obj (𝟙_ P)) := by
  let := (adjunction_additive a).1
  let := (adjunction_additive b).1
  have pos := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C)
  rw [← dom.fusionGlobalFPDim_div_induced k a, ← q.fusionGlobalFPDim_div_induced k b,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' pos.ne', inv_inj]

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal]
    {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]

open Functor.LaxMonoidal

/-- A prescribed character of the image of the induced unit is realized
by a monoidal triangle. Its identification with the original character is
part of the conclusion. -/
theorem factor_of_character (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T)
    (χ : T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B) :
    ∃ (U : D ⥤ B) (_ : U.Braided) (_ : U.Additive) (_ : U.Linear k)
      (i : F ⋙ U ≅ T) (_ : i.hom.IsMonoidal), factorCharacter a i = χ := by
  let A := R.mapMon.obj (Mon.trivial D)
  let ha := induced_condensable (k := k) a
  let tr := induced_transparent a
  let := ha.1.1
  let := RightModules.braidedOfTransparent A.X tr
  let H := dom.rightModuleEquivalence (k := k) a
  let := H.equiv.inverseMonoidal
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) T).2
  let K := RightModules.augmentedExtension T A χ
  let : K.Braided := RightModules.augmentedExtensionBraided T (CommMon.mk A.X) tr
    (q.transparent_image T tr) χ ha.1.2
  let s := RightModules.augmentedMonadAction T A χ
  let : ((rightModuleMonad A.X) : C ⥤ C).Additive := inferInstanceAs (tensorRight A.X).Additive
  let : K.Additive := inferInstanceAs s.extension.Additive
  let : K.Linear k := inferInstanceAs (s.extension.Linear k)
  let u := dom.freeIso (k := k) a
  have : u.hom.IsMonoidal := dom.freeIso_monoidal (k := k) a
  have : u.symm.hom.IsMonoidal := inferInstanceAs u.inv.IsMonoidal
  let v := Iso.compInverseIso (H := H.equiv) u.symm
  have : v.hom.IsMonoidal := compInverseIso_monoidal H.equiv u.symm
  let t := RightModules.augmentedFreeIso T A χ
  have : t.hom.IsMonoidal := RightModules.augmentedFreeIso_monoidal T (CommMon.mk A.X) χ tr
    (q.transparent_image T tr) ha.1.2
  let i := (Functor.associator F H.equiv.inverse K).symm ≪≫ Functor.isoWhiskerRight v K ≪≫ t
  have mi : i.hom.IsMonoidal := by
    simp only [i,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom]
    infer_instance
  refine ⟨H.symm.equiv.functor ⋙ K,inferInstance,inferInstance,inferInstance,i,mi,?_⟩
  let m := (rightModuleMonad A.X).adj.counit.app (𝟙_ (RightModules A.X))
  have hu : u.inv.app A.X ≫ H.equiv.functor.map m = a.counit.app (𝟙_ D) ≫ ε H.equiv.functor := by
    let := a.isLeftAdjoint
    let c := a.mapMon.counit.app (Mon.trivial D)
    have hc : c.hom = a.counit.app (𝟙_ D) := by
      change 𝟙 _ ≫ a.counit.app (𝟙_ D) ≫ 𝟙 _ = _
      simp
    rw [← hc]
    exact RightModules.augmentedFreeIso_counit F (CommMon.mk A.X) c tr
      (dom.transparent_image F tr) ha.1.2
  have hv : v.inv.app A.X ≫ H.equiv.inverse.map (a.counit.app (𝟙_ D)) = m ≫ ε H.equiv.inverse :=
    compInverseIso_evaluation H.equiv u.symm m _ hu
  have ht : t.inv.app A.X ≫ K.map m = χ.hom ≫ ε K :=
    RightModules.augmentedFreeIso_counit T (CommMon.mk A.X) χ tr (q.transparent_image T tr) ha.1.2
  have hi : i.inv.app A.X ≫ (H.equiv.inverse ⋙ K).map (a.counit.app (𝟙_ D)) =
      χ.hom ≫ ε (H.equiv.inverse ⋙ K) := by
    change ((t.inv.app A.X ≫ K.map (v.inv.app A.X)) ≫ 𝟙 _) ≫
      K.map (H.equiv.inverse.map (a.counit.app (𝟙_ D))) = _
    rw [Category.comp_id,Category.assoc,← K.map_comp,hv,K.map_comp,← Category.assoc,ht,
      Category.assoc,comp_ε]
  apply Mon.Hom.ext
  rw [factorCharacter_hom,← Category.assoc]
  change (i.inv.app A.X ≫ (H.equiv.inverse ⋙ K).map (a.counit.app (𝟙_ D))) ≫
    inv (ε (H.equiv.inverse ⋙ K)) = χ.hom
  rw [hi,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

/-- A dominant braided tensor functor factors through a second one
precisely when the first functor sends the induced algebra of the second
to an algebra admitting an augmentation. -/
theorem factor_iff_augmentation (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T) :
    (∃ (U : D ⥤ B) (_ : U.Braided) (_ : U.Additive) (_ : U.Linear k),
      MonoidallyIsomorphic (F ⋙ U) T) ↔
      Nonempty (T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B) := by
  constructor
  · rintro ⟨U,_,_,_,i,mi⟩
    exact ⟨factorCharacter a i⟩
  rintro ⟨χ⟩
  obtain ⟨U,bu,au,lu,i,mi,_⟩ := dom.factor_of_character a T q χ
  exact ⟨U,bu,au,lu,i,mi⟩

/-- When the two targets have equal global dimension, one obtains an
equivalence that realizes the specified character. The three categories
may have independent Hom universes. -/
theorem equivalence_of_character (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T)
    (χ : T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B)
    (dim : fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k) :
    ∃ (E : LinearBraidedEquivalence k D B) (i : F ⋙ E.equiv.functor ≅ T)
      (_ : i.hom.IsMonoidal), factorCharacter a i = χ := by
  obtain ⟨U,bu,au,lu,i,mi,h⟩ := dom.factor_of_character a T q χ
  have du : IsDominant U := q.of_comp_iso i
  let := (isEquivalence_iff_globalFPDim_of_dominant k U du).mpr dim
  exact ⟨{ equiv := U.asEquivalence, braided := bu, additive := au, linear := lu },i,mi,h⟩

/-- A character and the correct global dimension suffice to present a
dominant functor up to a linear braided equivalence over the source. -/
theorem equivalence_of_augmentation (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T)
    (χ : T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B)
    (dim : fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k) :
    ∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T := by
  obtain ⟨E,i,mi,_⟩ := dom.equivalence_of_character a T q χ dim
  exact ⟨E,i,mi⟩

/-- For dominant braided tensor functors, comparison over the common source
is equivalent to a character and equality of global dimensions. -/
theorem equivalence_iff_augmentation (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T) :
    (∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T) ↔
      Nonempty (T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B) ∧
        fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k := by
  constructor
  · rintro ⟨E,i⟩
    exact ⟨(dom.factor_iff_augmentation a T q).mp
      ⟨E.equiv.functor,inferInstance,inferInstance,inferInstance,i⟩,
      fusionGlobalFPDim_equivalence k E.equiv⟩
  · rintro ⟨⟨χ⟩,dim⟩
    exact dom.equivalence_of_augmentation a T q χ dim

section Order
open CondensableAlgebraClass
variable {P : Type*} [Category* P] [FusionCategory k P] [BraidedCategory P]
    {T : C ⥤ P} [T.Braided] [T.Linear k]
    {S : P ⥤ C} [S.LaxMonoidal]

/-- Factorization of braided quotients is exactly the embedding order on
their induced connected étale algebras. -/
theorem factor_iff_induced_le (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (q : IsDominant T) (b : T ⊣ S) [b.IsMonoidal] :
    (∃ (U : D ⥤ P) (_ : U.Braided) (_ : U.Additive) (_ : U.Linear k),
      MonoidallyIsomorphic (F ⋙ U) T) ↔
      of (induced_condensable (k := k) a) ≤ of (induced_condensable (k := k) b) := by
  let := (adjunction_additive b).1
  rw [dom.factor_iff_augmentation a T q,
    (b.mapMon.homEquiv (R.mapMon.obj (Mon.trivial D)) (Mon.trivial P)).nonempty_congr]
  exact ⟨fun ⟨f⟩ => ⟨ObjectProperty.homMk f⟩, fun ⟨f⟩ => ⟨f.hom⟩⟩

/-- Linear braided equivalence over the source is detected by the induced
algebra up to isomorphism. -/
theorem equivalence_iff_induced_iso (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (q : IsDominant T) (b : T ⊣ S) [b.IsMonoidal] :
    (∃ E : LinearBraidedEquivalence k D P, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T) ↔
      Nonempty (R.mapMon.obj (Mon.trivial D) ≅ S.mapMon.obj (Mon.trivial P)) := by
  let := (adjunction_additive b).1
  rw [dom.equivalence_iff_augmentation a T q, ← dom.factor_iff_augmentation a T q,
    dom.factor_iff_induced_le a q b,dom.globalFPDim_eq_iff_induced k a q b]
  apply Iff.trans _ (of_eq_of_iff (induced_condensable (k := k) a)
    (induced_condensable (k := k) b))
  exact ⟨fun h => h.1.eq_or_lt.resolve_right fun l => (strictMono_fpDim l).ne h.2,
    fun e => ⟨e.le,congrArg fpDim e⟩⟩

end Order

end CatLib.IsDominant
