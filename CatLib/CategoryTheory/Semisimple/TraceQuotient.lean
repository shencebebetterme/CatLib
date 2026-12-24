/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:30:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Semisimplicity of the quotient by a trace radical

For a locally finite linear abelian category over an algebraically closed field,
keep one representative of every indecomposable with nonzero trace of the identity.
Their images in the quotient are orthogonal Schur generators. This is the additive
part of Etingof–Ostrik, *On semisimplification of tensor categories*, Proposition 2.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
section Labels
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)

/-- The indecomposable objects `X` for which `tr (𝟙 X) ≠ 0`. -/
def survives : ObjectProperty C := fun X => Indecomposable X ∧ t.tr X (𝟙 X) ≠ 0

/-- Isomorphism classes of indecomposables surviving projection. -/
abbrev Label := Skeleton t.survives.FullSubcategory

/-- A representative in the original category of each label. -/
def rep (i : t.Label) : C := ((fromSkeleton _).obj i).obj

/-- The representative is indecomposable and its identity has nonzero trace. -/
theorem survives_rep (i : t.Label) : t.survives (t.rep i) := ((fromSkeleton _).obj i).property

end Labels

section Generators
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
variable [IsAlgClosed k] [LocallyFinite k C]

/-- On projected generators, every endomorphism is uniquely `a • 𝟙`. -/
theorem scalars {X : C} (h : t.survives X) :
    Function.Bijective (algebraMap k (End (t.project.obj X))) := by
  have len := LocallyFinite.finite_length (k := k) X
  have := t.simple_project len h.1 h.2
  have : Nontrivial (End (t.project.obj X)) := nontrivial_of_ne 1 0
    (fun he => id_nonzero _ (congrArg End.asHom he))
  refine ⟨(algebraMap k _).injective, fun g => ?_⟩
  obtain ⟨f,hf⟩ := t.project.map_surjective g.asHom
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (mt (IsZero.iff_id_eq_zero X).mpr h.1.1)
  have : Nontrivial (End X) := (End.homEquiv (X := X)).nontrivial
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨a, ha⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of f)
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso, Algebra.algebraMap_eq_smul_one,
    End.sub_asHom, End.smul_asHom, End.one_asHom] at ha
  have zero := (t.map_zero_iff (f - a • 𝟙 X)).mpr
    ((t.mem_radical_iff h.1 len h.1 _).mpr (.inr ha))
  rw [t.project.map_sub, t.project.map_smul, t.project.map_id, hf, sub_eq_zero] at zero
  exact ⟨a, End.ext zero.symm⟩

/-- Projecting a decomposition gives a finite sum `∑ j, p j ≫ q j = 𝟙 (Q X)` through labels. -/
theorem generate (X : C) :
    ∃ (n : ℕ) (a : Fin n → t.Label) (p : ∀ j, t.project.obj X ⟶ t.project.obj (t.rep (a j)))
      (q : ∀ j, t.project.obj (t.rep (a j)) ⟶ t.project.obj X),
      ∑ j, p j ≫ q j = 𝟙 (t.project.obj X) := by
  obtain ⟨n,A,d,⟨b⟩⟩ :=
    (LocallyFinite.finite_length (k := k) X).exists_indecomposable_decomposition
  let P (i : Fin n) := t.tr (A i) (𝟙 _) ≠ 0
  let p (i : Fin n) := t.project.map (b.hom ≫ biproduct.π A i)
  let q (i : Fin n) := t.project.map (biproduct.ι A i ≫ b.inv)
  have total : ∑ i, p i ≫ q i = 𝟙 (t.project.obj X) := by
    simp only [p,q,← t.project.map_comp,← t.project.map_sum,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π A _) (biproduct.ι A _) b.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id, t.project.map_id]
  have vanish : ∑ i : {i // ¬ P i}, p i.val ≫ q i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz := (t.isZero_project_iff (d i.val)).mpr (not_not.mp i.property)
    rw [hz.eq_zero_of_src (q i.val), comp_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype P, vanish, add_zero] at total
  let S (i : Subtype P) : t.survives.FullSubcategory := ⟨A i.val, d i.val, i.property⟩
  let e := (Fintype.equivFin (Subtype P)).symm
  let a (j) := toSkeleton (S (e j))
  let u (j) : t.project.obj (t.rep (a j)) ≅ t.project.obj (A (e j).val) :=
    t.project.mapIso (t.survives.ι.mapIso (fromSkeletonToSkeletonIso (S (e j))))
  refine ⟨_, a, fun j => p (e j).val ≫ (u j).inv, fun j => (u j).hom ≫ q (e j).val, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (e.sum_comp fun i => p i.val ≫ q i.val).trans total

/-- The projected representatives form Schur generators. For each object,
`∑ i, p i ≫ q i = 𝟙 X` after removing all zero-trace summands. -/
def generators : SchurGenerators k t.Label t.Quot where
  obj i := t.project.obj (t.rep i)
  scalars i := t.scalars (t.survives_rep i)
  orthogonal {i j} ne f := by
    obtain ⟨f,rfl⟩ := t.project.map_surjective f
    apply (t.map_zero_iff _).mpr
    rw [t.mem_radical_iff (t.survives_rep i).1 (LocallyFinite.finite_length (k := k) _)
      (t.survives_rep j).1]
    right
    intro iso
    apply ne
    let e : t.rep i ≅ t.rep j := asIso f
    have eq := congr_toSkeleton_of_iso (ObjectProperty.isoMk t.survives
      (X := (fromSkeleton _).obj i) (Y := (fromSkeleton _).obj j) e)
    simpa only [toSkeleton_fromSkeleton_obj] using eq
  generate X := t.generate X.as

end Generators

section Small
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [Abelian C] [Linear k C] [LocallyFinite k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) [Small.{u} t.Label]

/-- Index the generators in the universe of the scalar field, retaining
the original objects `Q (rep i)`. -/
def smallGenerators : SchurGenerators k (Shrink.{u} t.Label) t.Quot where
  obj i := t.generators.obj ((equivShrink.{u} t.Label).symm i)
  scalars _ := t.generators.scalars _
  orthogonal ne := t.generators.orthogonal ((equivShrink.{u} t.Label).symm.injective.ne ne)
  generate X := by
    obtain ⟨n,a,p,q,h⟩ := t.generators.generate X
    let e := equivShrink.{u} t.Label
    let b (i : Fin n) := eqToIso (congrArg t.generators.obj (e.symm_apply_apply (a i)))
    refine ⟨n, e ∘ a, fun i => p i ≫ (b i).inv, fun i => (b i).hom ≫ q i, ?_⟩
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Multiplicities of the projected indecomposables identify the quotient
with finite-dimensional vector spaces graded by their surviving classes. -/
def gradedEquivalence : t.Quot ≌ GradedVec k (Shrink.{u} t.Label) :=
  (Mat_.equivalenceSelfOfHasFiniteBiproducts t.Quot).symm.trans t.smallGenerators.gradedEquivalence

instance : t.gradedEquivalence.functor.Additive :=
  inferInstanceAs (Mat_.embedding t.Quot ⋙ t.smallGenerators.gradedEquivalence.functor).Additive

instance : t.gradedEquivalence.functor.Linear k :=
  inferInstanceAs ((Mat_.embedding t.Quot ⋙ t.smallGenerators.gradedEquivalence.functor).Linear k)

/-- The simple classes in the quotient correspond exactly to surviving
indecomposables in the source. -/
def simpleEquiv : t.Label ≃ SimpleClass t.Quot :=
  (equivShrink.{u} t.Label).trans (t.smallGenerators.simpleEquiv.trans
    (SimpleClass.equivOfEquivalence (Mat_.equivalenceSelfOfHasFiniteBiproducts t.Quot)))

/-- The class assigned to `i` is represented by the projected object `Q (rep i)`. -/
def simpleRepIso (i : t.Label) : (t.simpleEquiv i).rep ≅ t.project.obj (t.rep i) :=
  let e := Mat_.equivalenceSelfOfHasFiniteBiproducts t.Quot
  let j := equivShrink.{u} t.Label i
  SimpleClass.mapRepIso e.functor (t.smallGenerators.simpleEquiv j) ≪≫
    e.functor.mapIso (t.smallGenerators.repIso j) ≪≫ e.counitIso.app _ ≪≫
    eqToIso (congrArg t.generators.obj ((equivShrink.{u} t.Label).symm_apply_apply i))

/-- The abelian structure transported along `Q ≌ GradedVec k (Shrink t.Label)`
uses the original quotient addition. -/
@[instance_reducible] def abelian : Abelian t.Quot := by
  letI : HasFiniteProducts t.Quot :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence t.gradedEquivalence.functor⟩
  exact abelianOfEquivalence t.gradedEquivalence.functor

/-- Every object in the quotient is a finite biproduct of simple objects. -/
theorem semisimple : letI := t.abelian; ∀ X : t.Quot, IsFiniteSemisimple X := by
  let := t.abelian
  exact isFiniteSemisimple_of_equivalence t.gradedEquivalence (GradedVec.semisimple k)

end Small
end CatLib.CyclicTrace
