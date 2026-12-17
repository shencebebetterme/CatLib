/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:35:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence

/-! # Recognizing equivalences on simple objects

An additive linear functor between semisimple categories is an equivalence
if it bijects simple classes and the target simples have scalar endomorphisms.
Finite biproducts extend the computation on simples to all morphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.SimpleClass
universe u v
variable {k : Type*} [Field k] {C D : Type u} [Category.{v} C] [Category.{v} D]
  [Abelian C] [Abelian D] [Linear k C] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k]
  (e : SimpleClass C ≃ SimpleClass D) (image : ∀ i, F.obj i.rep ≅ (e i).rep)
attribute [local instance] Abelian.hasFiniteBiproducts
include e image

/-- The induced map on simple Hom spaces is bijective, including between distinct simples. -/
theorem map_bijective_on_simples (split : IsSplit k D) (i j : SimpleClass C) :
    Function.Bijective (F.map (X := i.rep) (Y := j.rep)) := by
  let (a : SimpleClass C) : Simple (F.obj a.rep) := Simple.of_iso (image a)
  constructor
  · apply (injective_iff_map_eq_zero (F.mapAddHom : (i.rep ⟶ j.rep) →+ _)).mpr
    intro f h
    by_contra nz
    let := isIso_of_hom_simple nz
    exact (isIso_iff_nonzero (F.map f)).mp inferInstance h
  · intro g
    by_cases eq : i = j
    · subst j
      obtain ⟨a, h⟩ := (split (F.obj i.rep)).2 (End.of g)
      refine ⟨a • 𝟙 _, ?_⟩
      rw [Functor.map_smul, F.map_id]
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h
    · have zero : g = 0 := by
        by_contra nz
        let := isIso_of_hom_simple nz
        exact eq (e.injective (by simpa using of_eq_iff.mpr ⟨(image i).symm ≪≫ asIso g ≪≫ image j⟩))
      exact ⟨0, (F.map_zero _ _).trans zero.symm⟩

/-- A linear functor inducing the specified bijection on simple objects is an equivalence. -/
theorem isEquivalence_of_simpleEquiv (split : IsSplit k D)
    (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y) : F.IsEquivalence := by
  let I := InducedCategory C (SimpleClass.rep (C := C))
  let J : I ⥤ C := inducedFunctor _
  let gen {A : Type u} [Category.{v} A] [Abelian A] (ss : ∀ X : A, IsFiniteSemisimple X)
      (a : SimpleClass C ≃ SimpleClass A) (H : I ⥤ A) (h : ∀ i : I, H.obj i ≅ (a i).rep)
      (X : A) : ∃ (n : ℕ) (s : Fin n → I), Nonempty ((⨁ fun i => H.obj (s i)) ≅ X) := by
    obtain ⟨n,V,hV,⟨iso⟩⟩ := ss X
    let (i : Fin n) : Simple (V i) := hV i
    let s (i : Fin n) : I := a.symm (of (V i))
    have eq (i : Fin n) : a (s i) = of (V i) := a.apply_symm_apply _
    exact ⟨n, s, ⟨biproduct.mapIso (fun i => h (s i) ≪≫ eqToIso (congrArg rep (eq i)) ≪≫ repOfIso (V i)) ≪≫ iso.symm⟩⟩
  let ff := fullyFaithfulInducedFunctor (SimpleClass.rep (C := C))
  let ff' : (J ⋙ F).FullyFaithful := {
    preimage := fun {i j} f => InducedCategory.homMk ((Equiv.ofBijective _ (map_bijective_on_simples F e image split i j)).symm f)
    map_preimage := fun {i j} f => (Equiv.ofBijective _ (map_bijective_on_simples F e image split i j)).apply_symm_apply f
    preimage_map := fun {i j} f => InducedCategory.hom_ext
      ((Equiv.ofBijective _ (map_bijective_on_simples F e image split i j)).symm_apply_apply f.hom) }
  let E := AdditiveEnvelope.equivalenceOfGenerators J ff (gen hc (Equiv.refl _) J (fun _ => Iso.refl _))
  let G := AdditiveEnvelope.equivalenceOfGenerators (J ⋙ F) ff' (gen hd e (J ⋙ F) image)
  let iso : E.functor ⋙ F ≅ G.functor := Mat_.liftUnique (J ⋙ F) (Mat_.lift J ⋙ F)
    (Functor.isoWhiskerRight (Mat_.embeddingLiftIso J) F)
  let := Functor.isEquivalence_of_iso iso.symm
  exact Functor.isEquivalence_of_comp_left E.functor F

end CatLib.SimpleClass
