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
namespace CatLib.IsDominant
open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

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

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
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
  let := (adjunction_additive a).1
  let := (adjunction_additive b).1
  let f := factorAlgebraMap a b i
  rw [dom.isEquivalence_factor_iff_globalFPDim k q i, dom.globalFPDim_eq_iff_induced k a q b]
  constructor
  · intro h
    have : IsIso ((Mon.forget C).map f) := (induced_condensable (k := k) a).isIso_of_fpDim
      (induced_condensable (k := k) b) f.hom h
    exact isIso_of_reflects_iso f (Mon.forget C)
  intro h
  exact fusionFPDim_iso k ((Mon.forget C).mapIso (asIso f))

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

end CatLib.IsDominant
