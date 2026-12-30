/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorAlgebra
public import CatLib.FusionCategory.DominantAugmentation
public import CatLib.TensorCategory.Module.TransformationDescent

/-! # Prescribing the comparison between dominant braided quotients

Every algebra homomorphism between the induced algebras is realized
by a linear braided functor with a monoidal comparison triangle.
Two such triangles induce the same algebra map exactly when a unique
monoidal isomorphism intertwines their comparisons. Different algebra
homomorphisms distinguish inequivalent triangles.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorFunctor MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace TensorFunctor

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    {T : C ⥤ B} [T.Monoidal] {S : B ⥤ C} [S.LaxMonoidal] (b : T ⊣ S) [b.IsMonoidal]
    {U V : D ⥤ B} [U.Monoidal] [V.Monoidal]
    (i : F ⋙ U ≅ T) [i.hom.IsMonoidal]

/-- A monoidal transformation respecting the two comparison triangles
at the induced unit identifies their algebra maps. -/
theorem factorAlgebraMap_eq_of (j : F ⋙ V ≅ T) [j.hom.IsMonoidal] (l : U ⟶ V) [l.IsMonoidal]
    (h : l.app (F.obj (R.obj (𝟙_ D))) ≫ j.hom.app (R.obj (𝟙_ D)) = i.hom.app (R.obj (𝟙_ D))) :
    factorAlgebraMap a b i = factorAlgebraMap a b j := by
  rw [factorAlgebraMap, factorAlgebraMap, Equiv.apply_eq_iff_eq]
  apply Mon.Hom.ext
  rw [factorCharacter_hom, factorCharacter_hom, ← counit_of_whiskerLeft a l,
    Functor.whiskerLeft_app, ← Category.assoc]
  congr 1
  apply (cancel_mono (j.hom.app _)).mp
  rw [Category.assoc, h, i.inv_hom_id_app, j.inv_hom_id_app]

/-- Comparison by a monoidal equivalence induces an isomorphism on the
right-adjoint images of the units. No dominance assumption is needed. -/
theorem isIso_factorAlgebraMap [U.IsEquivalence] : IsIso (factorAlgebraMap a b i) := by
  let E := U.asEquivalence
  let : E.functor.Monoidal := ‹U.Monoidal›
  let := E.inverseMonoidal
  let : i.symm.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  let j := Iso.compInverseIso (H := E) i.symm
  let : j.hom.IsMonoidal := compInverseIso_monoidal E i.symm
  refine ⟨factorAlgebraMap b a j, ?_, ?_⟩
  · rw [← factorAlgebraMap_comp a b a i j, ← factorAlgebraMap_id a]
    apply factorAlgebraMap_eq_of a a _ _ E.unitInv
    simp [factorComposite, j, ← E.inverse.map_comp_assoc]
    exact (Category.id_comp _).symm
  · rw [← factorAlgebraMap_comp b a b j i, ← factorAlgebraMap_id b]
    apply factorAlgebraMap_eq_of b b _ _ E.counit
    let X := S.obj (𝟙_ B)
    change E.counit.app _ ≫ 𝟙 _ = 𝟙 _ ≫ E.functor.map (j.hom.app X) ≫ i.hom.app X
    rw [Category.id_comp, Category.comp_id, show j.hom.app X =
      E.inverse.map (i.inv.app X) ≫ E.unitInv.app (F.obj X) by simp [j],
      E.functor.map_comp, ← E.counit_app_functor, Category.assoc]
    erw [E.counit_naturality_assoc (i.inv.app X), i.inv_hom_id_app, Category.comp_id]

/-- A faithful factor gives a monomorphism on induced algebras, already
on the carriers. This requires neither separability nor semisimplicity. -/
theorem factorAlgebraMap_mono [U.Faithful] : Mono (factorAlgebraMap a b i).hom := by
  constructor
  intro X g h e
  apply (a.homEquiv X (𝟙_ D)).symm.injective
  apply U.map_injective
  have t := congrArg (fun f => T.map f ≫ b.counit.app (𝟙_ B)) e
  rw [T.map_comp, T.map_comp, Category.assoc, Category.assoc, factorAlgebraMap_counit,
    factorCharacter_hom] at t
  erw [i.inv.naturality_assoc g, i.inv.naturality_assoc h] at t
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, U.map_comp, U.map_comp]
  apply (cancel_mono (inv (Functor.LaxMonoidal.ε U))).mp
  apply (cancel_epi (i.inv.app X)).mp
  simp only [Category.assoc]
  exact t

end TensorFunctor

namespace IsDominant

/-- The image of a dominant functor generates a semisimple target by retracts. -/
theorem generates {C D : Type*} [Category* C] [Category* D] [Abelian D]
    {F : C ⥤ D} (dom : IsDominant F) (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    RetractPres.Generates F.obj := by
  intro Y
  obtain ⟨X,⟨r⟩⟩ := (IsDominant.iff_retract ss).mp dom Y
  refine ⟨1,fun _ => X,⟨fun _ => r.i,fun _ => r.r,?_⟩⟩
  simp

section Descent
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B]
    [RightRigidCategory C] [Abelian D] [Preadditive B] [MonoidalPreadditive B]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal]
    {T : C ⥤ B} [T.Monoidal] {S : B ⥤ C} [S.LaxMonoidal]
    {U V : D ⥤ B} [U.Monoidal] [V.Monoidal] [U.Additive] [V.Additive]

/-- Equality of the maps between induced algebras detects unique
intertwining isomorphisms. Neither braidings nor dominance of the second
functor are needed for this direction of descent. -/
theorem factorAlgebraMap_eq_iff_unique (dom : IsDominant F) (ss : ∀ Y : D, IsFiniteSemisimple Y)
    (a : F ⊣ R) [a.IsMonoidal] (b : T ⊣ S) [b.IsMonoidal]
    (i : F ⋙ U ≅ T) (j : F ⋙ V ≅ T) [i.hom.IsMonoidal] [j.hom.IsMonoidal] :
    factorAlgebraMap a b i = factorAlgebraMap a b j ↔
      ∃! l : U ≅ V, l.hom.IsMonoidal ∧ Functor.whiskerLeft F l.hom ≫ j.hom = i.hom := by
  rw [factorAlgebraMap,factorAlgebraMap,Equiv.apply_eq_iff_eq]
  exact factorCharacter_eq_iff a (dom.generates ss) i j

end Descent

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal]

/-- Realize a prescribed algebra homomorphism by a comparison functor. -/
theorem factor_of_algebraMap {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
    {T : C ⥤ B} [T.Braided] [T.Linear k] {S : B ⥤ C} [S.LaxMonoidal]
    (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal] (q : IsDominant T)
    (b : T ⊣ S) [b.IsMonoidal] (f : R.mapMon.obj (Mon.trivial D) ⟶ S.mapMon.obj (Mon.trivial B)) :
    ∃ (U : D ⥤ B) (_ : U.Braided) (_ : U.Additive) (_ : U.Linear k)
      (i : F ⋙ U ≅ T) (_ : i.hom.IsMonoidal), factorAlgebraMap a b i = f := by
  let := (adjunction_additive b).1
  let e := b.mapMon.homEquiv (R.mapMon.obj (Mon.trivial D)) (Mon.trivial B)
  obtain ⟨U,bu,au,lu,i,mi,h⟩ := dom.factor_of_character a T q (e.symm f)
  exact ⟨U,bu,au,lu,i,mi,(congrArg e h).trans (e.apply_symm_apply f)⟩

variable {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
    {T : C ⥤ B} [T.Braided] [T.Linear k] {S : B ⥤ C} [S.LaxMonoidal]

/-- A monoidal comparison functor is an equivalence exactly when
its algebra map is invertible. -/
theorem isEquivalence_iff_isIso_factorAlgebraMap (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (q : IsDominant T) (b : T ⊣ S) [b.IsMonoidal]
    {U : D ⥤ B} [U.Monoidal] (i : F ⋙ U ≅ T) [i.hom.IsMonoidal] :
    U.IsEquivalence ↔ IsIso (factorAlgebraMap a b i) := by
  refine ⟨fun h => isIso_factorAlgebraMap a b i, ?_⟩
  intro h
  let := (adjunction_additive a).1
  let := (adjunction_additive b).1
  let := Functor.additive_of_iso i.symm
  let : U.Additive := dom.additive_of_comp (IsMultifusionCategory.semisimple k)
  let f := factorAlgebraMap a b i
  obtain ⟨V,bv,av,lv,j,mj,hj⟩ := q.factor_of_algebraMap b dom a (inv f)
  obtain ⟨η, _, _⟩ := (dom.factorAlgebraMap_eq_iff_unique
    (IsMultifusionCategory.semisimple k) a a (factorComposite i j) F.rightUnitor).mp (by
      rw [factorAlgebraMap_comp a b a i j, hj, factorAlgebraMap_id]
      exact IsIso.hom_inv_id f)
  obtain ⟨ε, _, _⟩ := (q.factorAlgebraMap_eq_iff_unique
    (IsMultifusionCategory.semisimple k) b b (factorComposite j i) T.rightUnitor).mp (by
      rw [factorAlgebraMap_comp b a b j i, hj, factorAlgebraMap_id]
      exact IsIso.inv_hom_id f)
  exact (CategoryTheory.Equivalence.mk U V η.symm ε).isEquivalence_functor

/-- An isomorphism of induced algebras lifts to a linear braided
equivalence over the source inducing the specified isomorphism. -/
theorem equivalence_of_induced_iso (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (q : IsDominant T) (b : T ⊣ S) [b.IsMonoidal]
    (f : R.mapMon.obj (Mon.trivial D) ≅ S.mapMon.obj (Mon.trivial B)) :
    ∃ (E : LinearBraidedEquivalence k D B) (i : F ⋙ E.equiv.functor ≅ T)
      (_ : i.hom.IsMonoidal), factorAlgebraMap a b i = f.hom := by
  obtain ⟨U,bu,au,lu,i,mi,h⟩ := dom.factor_of_algebraMap a q b f.hom
  have := (dom.isEquivalence_iff_isIso_factorAlgebraMap a q b i).mpr (by rw [h]; infer_instance)
  exact ⟨{ equiv := U.asEquivalence, braided := bu, additive := au, linear := lu },i,mi,h⟩

/-- Linear braided equivalence over the source is detected by the induced
algebra up to isomorphism, in arbitrary characteristic. -/
theorem equivalence_iff_induced_iso (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (q : IsDominant T) (b : T ⊣ S) [b.IsMonoidal] :
    (∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T) ↔
      Nonempty (R.mapMon.obj (Mon.trivial D) ≅ S.mapMon.obj (Mon.trivial B)) := by
  constructor
  · rintro ⟨E,i,mi⟩
    have := isIso_factorAlgebraMap a b i
    exact ⟨asIso (factorAlgebraMap a b i)⟩
  rintro ⟨f⟩
  obtain ⟨E,i,mi,_⟩ := dom.equivalence_of_induced_iso a q b f
  exact ⟨E,i,mi⟩

end IsDominant
end CatLib
