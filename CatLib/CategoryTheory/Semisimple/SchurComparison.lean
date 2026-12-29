/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:02:39 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.IdempotentFunctor
public import CatLib.CategoryTheory.Semisimple.FullImage
public import CatLib.CategoryTheory.Semisimple.SchurFamily
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
public import CatLib.Classification.InvariantEquivalence

/-! # Schur generators in a category with finite sums

The splitting condition gives an orthogonal decomposition even before
adjoining sums. When finite sums already exist, the multiplicity functor
itself is an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.SchurGenerators
open CategoryTheory CategoryTheory.Semisimple Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Decomposition
variable {K I H : Type*} [Field K] [Category* H] [Preadditive H] [Linear K H]
    (d : SchurGenerators K I H)

/-- Change the names and universe of the simple labels, retaining the
objects and their scalar maps. -/
def reindex {J : Type*} (e : I ≃ J) : SchurGenerators K J H where
  obj i := d.obj (e.symm i)
  scalars _ := d.scalars _
  orthogonal ne := d.orthogonal (e.symm.injective.ne ne)
  generate X := by
    obtain ⟨n,a,p,q,h⟩ := d.generate X
    let b (i : Fin n) := eqToIso (congrArg d.obj (e.symm_apply_apply (a i)))
    refine ⟨n, e ∘ a, fun i => p i ≫ (b i).inv, fun i => (b i).hom ≫ q i, ?_⟩
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

theorem homOrthogonal : HomOrthogonal d.obj :=
  fun _ _ h => subsingleton_of_forall_eq 0 (d.orthogonal h)

theorem scalar_end (i : I) (f : d.obj i ⟶ d.obj i) : ∃ c : K, f = c • 𝟙 (d.obj i) := by
  obtain ⟨c,hc⟩ := (d.scalars i).surjective (End.of f)
  exact ⟨c, congrArg End.asHom hc.symm⟩

theorem decomposed (X : H) : Nonempty (Decomposition d.obj X) := by
  obtain ⟨_,a,p,q,h⟩ := d.generate X
  exact Decomposition.nonempty_of_sum_comp_eq_id d.homOrthogonal d.scalar_end a p q h

theorem simple_obj (i : I) : Simple (d.obj i) :=
  simple_of_forall_decomposition d.homOrthogonal d.scalar_end d.decomposed i (d.generator_id_ne_zero i)

theorem exists_iso_simple (S : H) [Simple S] : ∃ i, Nonempty (d.obj i ≅ S) :=
  exists_iso_of_simple (d.decomposed S).some

/-- The Schur family already parametrizes the simple classes before
adjoining sums. The label, Hom and field universes are independent. -/
def simpleClassEquiv : I ≃ SimpleClass H :=
  SimpleClass.equivOfRepresentatives d.obj d.simple_obj
    (fun _ _ e => by
      by_contra h
      exact d.generator_id_ne_zero _ (by
        rw [← e.some.hom_inv_id, d.orthogonal h e.some.hom, Limits.zero_comp]))
    (fun S _ => by
      obtain ⟨i,⟨e⟩⟩ := d.exists_iso_simple S
      exact ⟨i,⟨e.symm⟩⟩)

def simpleClassRepIso (i : I) : (d.simpleClassEquiv i).rep ≅ d.obj i :=
  letI := d.simple_obj i
  SimpleClass.repOfIso _

/-- Recognition on all the objects of the original category. -/
theorem simpleClassEquiv_eq_iff (i : I) (S : H) [Simple S] :
    d.simpleClassEquiv i = SimpleClass.of S ↔ Nonempty (d.obj i ≅ S) :=
  letI := d.simple_obj i
  SimpleClass.of_eq_iff

theorem existsUnique_iso_simple (S : H) [Simple S] :
    ∃! i, Nonempty (d.obj i ≅ S) := by
  simp only [← d.simpleClassEquiv_eq_iff]
  exact d.simpleClassEquiv.bijective.existsUnique _

/-- The simple label is a complete invariant for isomorphism. -/
theorem classifiedBy_label :
    ClassifiedBy (isIsomorphicSetoid (ObjectProperty.FullSubcategory (Simple : ObjectProperty H)))
      (fun S => d.simpleClassEquiv.symm (toSkeleton S)) (fun _ => True) :=
  ClassifiedBy.ofLabels d.simpleClassEquiv.symm (fun _ => rfl)

end Decomposition

universe u
variable {K I : Type u} [Field K] {H : Type*} [Category.{u} H] [Preadditive H]
    [Linear K H] [HasFiniteBiproducts H] (d : SchurGenerators K I H)

theorem multiplicities_isEquivalence : d.multiplicities.IsEquivalence := by
  let := d.fullyFaithful.full
  let := d.fullyFaithful.faithful
  have : d.multiplicities.EssSurj := by
    constructor
    intro X
    obtain ⟨_, a, ⟨e⟩⟩ := d.exists_biproduct_multiplicities X
    exact ⟨⨁ a, ⟨d.multiplicities.mapBiproduct a ≪≫ e⟩⟩
  exact {}

/-- Equivalence to graded vector spaces without adjoining another additive envelope. -/
def comparison : H ≌ GradedVec K I :=
  let := d.multiplicities_isEquivalence
  d.multiplicities.asEquivalence

instance : d.comparison.functor.Additive := inferInstanceAs d.multiplicities.Additive
instance : d.comparison.functor.Linear K := inferInstanceAs (d.multiplicities.Linear K)

def comparison_obj (i : I) : d.comparison.functor.obj (d.obj i) ≅ GradedVec.line K i :=
  d.generatorIso i

end CatLib.SchurGenerators
