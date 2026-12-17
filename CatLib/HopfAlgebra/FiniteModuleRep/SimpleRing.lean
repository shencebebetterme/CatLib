/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:37:09 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Semisimple
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.CategoryTheory.FGModuleSimple
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.Models.FiniteVectorSpaces
public import CatLib.FusionCategory.Equivalence
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Simple algebras and equivalences with vector spaces

For a finite-dimensional algebra, Wedderburn–Artin says that simplicity is
equivalent to semisimplicity and a unique simple module up to isomorphism.
Over an algebraically closed field, multiplicity spaces for that simple
module then give an equivalence with finite-dimensional vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) [Field k]

section Small
variable (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- The simple modules over a simple Artinian ring all have the same class. -/
private theorem uniqueSimple [IsSimpleRing A] [IsArtinianRing A] :
    Nonempty (Unique (SimpleClass (FGModuleCat.{u} A))) := by
  let := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing (R := A) |>.mpr inferInstance
  obtain ⟨I, hI⟩ := IsAtomic.exists_atom (Ideal A)
  let : IsSimpleModule A I := isSimpleModule_iff_isAtom.mpr hI
  let S := FGModuleCat.of A I
  let : Simple S := (FGModuleCat.simple_iff_isSimpleModule S).mpr ‹IsSimpleModule A I›
  refine ⟨⟨⟨SimpleClass.of S⟩, fun i => ?_⟩⟩
  change i = SimpleClass.of S
  rw [← SimpleClass.of_rep i, SimpleClass.of_eq_iff]
  have : IsSimpleModule A i.rep := (FGModuleCat.simple_iff_isSimpleModule i.rep).mp inferInstance
  obtain ⟨J, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A i.rep
  let := IsSimpleModule.congr e.symm
  obtain ⟨f⟩ := IsSimpleRing.isIsotypic A A I J
  exact ⟨(e.trans f).toFGModuleCatIso⟩

include k in
/-- For a semisimple algebra, every quotient splits already in the category
of finitely generated modules. -/
private theorem semisimpleFG [IsSemisimpleRing A] [IsNoetherianRing A]
    (X : FGModuleCat.{u} A) : IsFiniteSemisimple X := by
  let := finiteAbelian_fgModuleCat k A
  refine semisimple_of_split_sequences (fun S ex _ => ?_) (LocallyFinite.finite_length (k := k) X)
  let F := forget₂ (FGModuleCat A) (ModuleCat A)
  let : Module.Projective A (F.obj S.X₃) := Module.projective_of_isSemisimpleRing A _
  let : Projective S.X₃ := F.projective_of_map_projective (inferInstanceAs (Projective (F.obj S.X₃)))
  exact ⟨ex.splittingOfProjective⟩

/-- Over an algebraically closed field, the unique simple module gives a
single multiplicity space for each finite-dimensional representation. -/
private theorem exists_linearEquivalence_of_isSimpleRing_small [IsAlgClosed k] [IsSimpleRing A] :
    ∃ E : FiniteModuleRep k A ≌ FGModuleCat.{u} k, E.functor.Linear k := by
  let := IsArtinianRing.of_finite k A
  let := IsNoetherianRing.of_finite k A
  let := finiteAbelian_fgModuleCat k A
  let := (uniqueSimple A).some
  let : Unique (SimpleClass (FGModuleCat.{u} k)) :=
    ⟨⟨_⟩, FiniteVectorSpaces.simpleClass_eq_line k⟩
  let a : PUnit.{u+1} ≃ SimpleClass (FGModuleCat.{u} A) := Equiv.ofUnique _ _
  let b : PUnit.{u+1} ≃ SimpleClass (FGModuleCat.{u} k) := Equiv.ofUnique _ _
  let e := SimpleClass.gradedEquivalence a (split_of_isAlgClosed _ k) (semisimpleFG k A)
  let f := SimpleClass.gradedEquivalence b (split_of_isAlgClosed _ k) (FiniteVectorSpaces.semisimple k)
  let : e.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities (k := k) a).Linear k)
  let : f.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities (k := k) b).Linear k)
  exact ⟨(fgEquivalence k A).trans (e.trans f.symm),
    inferInstanceAs (((fgEquivalence k A).functor ⋙ e.functor ⋙ f.inverse).Linear k)⟩

/-- In the converse direction even an ordinary equivalence suffices,
without any condition of algebraic closure on the field. -/
private theorem isSimpleRing_of_equivalence_small (e : FiniteModuleRep k A ≌ FGModuleCat.{u} k) :
    IsSimpleRing A := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := IsNoetherianRing.of_finite k A
  let := isSemisimpleRing_of_semisimple k A
    (isFiniteSemisimple_of_equivalence e (FiniteVectorSpaces.semisimple k))
  let E := (fgEquivalence k A).symm.trans e
  refine (isSimpleRing_isArtinianRing_iff.mpr ⟨inferInstance, ?_, ?_⟩).1
  · intro I hI J hJ
    let X := FGModuleCat.of A I
    let Y := FGModuleCat.of A J
    have : Simple X := (FGModuleCat.simple_iff_isSimpleModule X).mpr hI
    have : Simple Y := (FGModuleCat.simple_iff_isSimpleModule Y).mpr hJ
    have := simple_obj E.functor X
    have := simple_obj E.functor Y
    let i := (FiniteVectorSpaces.line_iso_simple k (E.functor.obj X)).some
    let j := (FiniteVectorSpaces.line_iso_simple k (E.functor.obj Y)).some
    exact ⟨FGModuleCat.isoToLinearEquiv (E.functor.preimageIso (j.symm ≪≫ i))⟩
  · let X := E.inverse.obj (FGModuleCat.of k k)
    let := FiniteVectorSpaces.simple_line k
    have : Simple X := simple_obj E.inverse _
    have : IsSimpleModule A X := (FGModuleCat.simple_iff_isSimpleModule X).mp inferInstance
    let := IsSimpleModule.nontrivial A X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨0, 1, fun h => hx ?_⟩
    exact (one_smul A x).symm.trans ((congrArg (· • x) h.symm).trans (zero_smul A x))

end Small

variable (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A finite-dimensional simple algebra over an algebraically closed field
has a linear equivalence of its representation category with vector spaces. -/
theorem exists_linearEquivalence_of_isSimpleRing [IsAlgClosed k] [IsSimpleRing A] :
    ∃ E : FiniteModuleRep k A ≌ FGModuleCat.{u} k, E.functor.Linear k := by
  let := Module.Finite.small.{u} k A
  let i : Shrink.{u} A ≃ₐ[k] A := Shrink.algEquiv k A
  let := IsSimpleRing.of_ringEquiv i.symm.toRingEquiv inferInstance
  let e := restrictEquivalence k i
  let : e.functor.Linear k := inferInstanceAs ((restrict k i.toAlgHom).Linear k)
  obtain ⟨f, hf⟩ := exists_linearEquivalence_of_isSimpleRing_small k (Shrink.{u} A)
  exact ⟨e.trans f, inferInstanceAs ((e.functor ⋙ f.functor).Linear k)⟩

/-- An ordinary equivalence with vector spaces forces simplicity, over any field.
The representation spaces may be in a smaller universe than the algebra. -/
theorem isSimpleRing_of_equivalence (e : FiniteModuleRep k A ≌ FGModuleCat.{u} k) :
    IsSimpleRing A := by
  let := Module.Finite.small.{u} k A
  let i : A ≃ₐ[k] Shrink.{u} A := (Shrink.algEquiv k A).symm
  let f := restrictEquivalence k i
  exact IsSimpleRing.of_ringEquiv i.symm.toRingEquiv
    (isSimpleRing_of_equivalence_small k _ (f.trans e))

/-- A categorical criterion for simplicity of a finite-dimensional algebra. -/
theorem isSimpleRing_iff_linearEquivalence [IsAlgClosed k] :
    IsSimpleRing A ↔ ∃ E : FiniteModuleRep k A ≌ FGModuleCat.{u} k, E.functor.Linear k := by
  constructor
  · intro h
    exact exists_linearEquivalence_of_isSimpleRing k A
  · rintro ⟨e, _⟩
    exact isSimpleRing_of_equivalence k A e

end CatLib.FiniteModuleRep
