/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:20:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RestrictedHom
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-! # A projective family with one-dimensional values on simple objects

It suffices to have projective covers in an ambient abelian category.
The coproduct may be infinite. Each map to a simple vanishes on every
summand except that simple's own cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictedHom
open CategoryTheory Limits

universe u
variable {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category.{u} D] [Abelian D]
    (J : C ⥤ D) [J.Additive] [J.Full] [J.Faithful] [PreservesFiniteLimits J]

/-- A full faithful left exact embedding with coseparating image preserves simples. -/
theorem simple_obj (cosep : (ObjectProperty.ofObj J.obj).IsCoseparating)
    (S : C) [Simple S] : Simple (J.obj S) := by
  constructor
  intro Y m hm
  constructor
  · intro iso z
    apply id_nonzero S
    apply J.map_injective
    rw [J.map_id, J.map_zero]
    exact (cancel_epi m).mp (by simp [z])
  · intro ne
    have : Epi m := by
      apply Preadditive.epi_of_cancel_zero
      intro T f h
      apply cosep
      rintro _ ⟨X⟩ g
      rw [zero_comp]
      obtain ⟨a,ha⟩ := J.map_surjective (f ≫ g)
      rw [← ha]
      by_cases z : a = 0
      · simp [z]
      have := mono_of_nonzero_from_simple z
      exact (ne ((cancel_mono (J.map a)).mp (by rw [ha, ← Category.assoc, h]; simp))).elim
    exact isIso_of_mono_of_epi m

variable {k : Type*} [Field k] [Linear k C]
    (P : SimpleClass C → D) [HasCoproduct P]
    (p : ∀ i, P i ⟶ J.obj i.rep)
    (ess : ∀ i, IsEssentialEpi (p i))

omit [PreservesFiniteLimits J] in
include ess in
/-- The restricted Hom on a simple representative is its whole endomorphism
space. Only the coordinate of the corresponding cover can contribute. -/
def repEquiv (sim : ∀ S : C, [Simple S] → Simple (J.obj S)) (i : SimpleClass C) :
    (i.rep ⟶ i.rep) ≃ₗ[k] (functor k J (∐ P)).obj i.rep := by
  classical
  let v : ∀ j, P j ⟶ J.obj i.rep := fun j => if h : j = i then h ▸ p j else 0
  let b := Sigma.desc v
  have bi : Sigma.ι P i ≫ b = p i := by simp [b, v]
  let L : (i.rep ⟶ i.rep) →ₗ[k] (functor k J (∐ P)).obj i.rep := {
    toFun g := b ≫ J.map g
    map_add' g h := by
      change b ≫ J.map (g + h) = b ≫ J.map g + b ≫ J.map h
      simp [Preadditive.comp_add]
    map_smul' r g := by
      change b ≫ J.map (r • g) = (b ≫ J.map g) ≫ J.map (r • 𝟙 i.rep)
      simp [← J.map_comp, Linear.comp_smul] }
  apply LinearEquiv.ofBijective L
  constructor
  · have := (ess i).epi
    intro g h eq
    change b ≫ J.map g = b ≫ J.map h at eq
    apply J.map_injective
    apply (cancel_epi (p i)).mp
    rw [← bi, Category.assoc, Category.assoc, eq]
  intro f
  change ∐ P ⟶ J.obj i.rep at f
  have fac (j : SimpleClass C) : ∃ g : j.rep ⟶ i.rep, p j ≫ J.map g = Sigma.ι P j ≫ f := by
    have := sim i.rep
    have := sim j.rep
    obtain ⟨a,e⟩ := (ess j).factors (Sigma.ι P j ≫ f)
    obtain ⟨g,rfl⟩ := J.map_surjective a
    exact ⟨g,e⟩
  obtain ⟨g,hg⟩ := fac i
  refine ⟨g, ?_⟩
  change b ≫ J.map g = f
  apply Sigma.hom_ext
  intro j
  by_cases h : j = i
  · subst j
    rw [← Category.assoc, bi, hg]
  · obtain ⟨t,ht⟩ := fac j
    have z : t = 0 := by
      by_contra ne
      have := isIso_of_hom_simple ne
      exact h (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso t⟩)
    simp [b, v, h, ← ht, z]

/-- In the split case the endomorphisms of a simple object are scalar. -/
theorem finrank_end_of_split (split : IsSplit k C) (S : C) [Simple S] :
    Module.finrank k (S ⟶ S) = 1 := by
  apply (finrank_eq_one_iff_of_nonzero' (K := k) (𝟙 S) (id_nonzero S)).mpr
  intro g
  obtain ⟨a,ha⟩ := (split S).surjective (End.of g)
  rw [Algebra.algebraMap_eq_smul_one] at ha
  exact ⟨a, congrArg End.asHom ha⟩

omit [PreservesFiniteLimits J] in
include ess in
/-- For a split category the simple endomorphism space is a line. -/
theorem finrank_rep (sim : ∀ S : C, [Simple S] → Simple (J.obj S))
    (split : IsSplit k C) (i : SimpleClass C) :
    Module.finrank k ((functor k J (∐ P)).obj i.rep) = 1 := by
  rw [← (repEquiv (k := k) J P p ess sim i).finrank_eq]
  exact finrank_end_of_split split i.rep

/-- Essential smallness of the category bounds the set of simple classes. -/
theorem small_simpleClass [EssentiallySmall.{u} C] : Small.{u} (SimpleClass C) := by
  have := (essentiallySmall_iff.{u} C).mp inferInstance |>.1
  apply small_of_injective (f := fun i : SimpleClass C => toSkeleton i.rep)
  intro i j h
  simpa using SimpleClass.of_eq_iff.mpr (toSkeleton_eq_toSkeleton_iff.mp h)

variable [PreservesFiniteColimits J]

/-- Restrict Hom from the sum of covers. The resulting exact functor realizes
each simple object on a copy of its endomorphism space. -/
theorem exists_endFunctor [EssentiallySmall.{u} C] [HasCoproducts.{u} D]
    (sim : ∀ S : C, [Simple S] → Simple (J.obj S))
    (covers : ∀ S : C, [Simple S] → ∃ (P : D) (p : P ⟶ J.obj S),
      Projective P ∧ IsEssentialEpi p) :
    ∃ F : C ⥤ ModuleCat.{u} k, F.Additive ∧ F.Linear k ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X : C, [Simple X] → Nonempty ((X ⟶ X) ≃ₗ[k] F.obj X) := by
  choose Q q proj hq using fun i : SimpleClass C => covers i.rep
  have := small_simpleClass.{u} (C := C)
  have := hasCoproductsOfShape_of_small.{u} D (SimpleClass C)
  have : Projective (∐ Q) := by
    constructor
    intro X Y f g hg
    refine ⟨Sigma.desc fun i => Projective.factorThru (Sigma.ι Q i ≫ f) g, ?_⟩
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, Sigma.ι_comp_desc, Projective.factorThru_comp]
  let F := functor k J (∐ Q)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro X s
  let e := SimpleClass.repOfIso X
  exact ⟨Linear.homCongr k e.symm e.symm ≪≫ₗ repEquiv J Q q hq sim (SimpleClass.of X) ≪≫ₗ
    (F.mapIso e).toLinearEquiv⟩

/-- Restrict Hom from the sum of covers. A finite-length induction ensures
the result takes values in finite-dimensional vector spaces and is faithful. -/
theorem exists_functor [EssentiallySmall.{u} C] [HasCoproducts.{u} D]
    (sim : ∀ S : C, [Simple S] → Simple (J.obj S))
    (covers : ∀ S : C, [Simple S] → ∃ (P : D) (p : P ⟶ J.obj S),
      Projective P ∧ IsEssentialEpi p)
    (split : IsSplit k C) (length : ∀ X : C, HasFiniteLength X) :
    ∃ F : C ⥤ ModuleCat.{u} k, F.Additive ∧ F.Linear k ∧ F.Faithful ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ X, FiniteDimensional k (F.obj X)) ∧
      ∀ X : C, [Simple X] → Module.finrank k (F.obj X) = 1 := by
  obtain ⟨F, _, _, _, _, val⟩ := exists_endFunctor (k := k) J sim covers
  have lines (X : C) [Simple X] : Module.finrank k (F.obj X) = 1 := by
    rw [← (val X).some.finrank_eq]
    exact finrank_end_of_split split X
  exact ⟨F, inferInstance, inferInstance, SimpleLine.faithful F lines length, inferInstance,
    inferInstance, fun X => SimpleLine.finite F lines (length X), lines⟩

end CatLib.RestrictedHom
