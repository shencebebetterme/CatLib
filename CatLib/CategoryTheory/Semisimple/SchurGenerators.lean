/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:47:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.FusionCategory.Equivalence
public import CatLib.Models.GradedVec.LineTensor

/-! # Split semisimplicity of a matrix envelope

Suppose a linear category `H` has orthogonal objects `Sᵢ` with scalar
endomorphisms, and every identity is a finite sum of composites through
them. No finite sums or kernels are required in `H`. The functor
`X ↦ (Hom(Sᵢ,X))ᵢ` identifies the additive envelope `Mat_ H` with finite
dimensional graded vector spaces. For finite `I` this gives a split finite
semisimple abelian category whose simples are the singleton matrices `[Sᵢ]`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§1.5, 1.8
on split semisimple and finite abelian categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A family of orthogonal Schur objects generating by finite sums and
retracts. The equation `∑ pⱼ ≫ qⱼ = id` makes sense before adjoining sums. -/
structure SchurGenerators (k I H : Type*) [Field k] [Category* H] [Preadditive H] [Linear k H] where
  /-- The chosen objects `Sᵢ`. -/
  obj : I → H
  /-- Every endomorphism of `Sᵢ` is uniquely of the form `a • id`. -/
  scalars (i : I) : Function.Bijective (algebraMap k (End (obj i)))
  /-- Distinct labels have no nonzero morphisms between them. -/
  orthogonal {i j : I} (ne : i ≠ j) (f : obj i ⟶ obj j) : f = 0
  /-- Each identity factors additively through a finite family of the generators. -/
  generate (X : H) : ∃ (n : ℕ) (a : Fin n → I) (p : ∀ t, X ⟶ obj (a t))
    (q : ∀ t, obj (a t) ⟶ X), ∑ t, p t ≫ q t = 𝟙 X

/-- A linear fully faithful functor preserves and reflects the condition
`End(X) = k` via the canonical scalar homomorphism. -/
theorem bijective_algebraMap_end_map_iff (k : Type*) [Field k]
    {H C : Type*} [Category* H] [Category* C] [Preadditive H] [Preadditive C] [Linear k H] [Linear k C]
    (J : H ⥤ C) [J.Linear k] (ff : J.FullyFaithful) (X : H) :
    Function.Bijective (algebraMap k (End (J.obj X))) ↔ Function.Bijective (algebraMap k (End X)) := by
  let F : End X → End (J.obj X) := fun f => End.of (J.map f.asHom)
  have b : Function.Bijective F := by
    constructor
    · exact fun f g h => End.ext (ff.map_injective (congrArg End.asHom h))
    · exact fun f => ⟨End.of (ff.preimage f.asHom), End.ext (ff.map_preimage _)⟩
  have e : ⇑(algebraMap k (End (J.obj X))) = F ∘ algebraMap k (End X) := by
    funext a
    apply End.ext
    change a • 𝟙 _ = J.map (a • 𝟙 _)
    rw [J.map_smul, J.map_id]
  rw [e]
  exact b.of_comp_iff' _

/-- Identify the representative of the inverse image of a simple class
using a specified isomorphism in the target of an equivalence. -/
def SimpleClass.inverseRepIso {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] (E : A ≌ B)
    {X : A} {Y : B} [Simple Y] (e : E.functor.obj X ≅ Y) :
    ((SimpleClass.equivOfEquivalence E).symm (SimpleClass.of Y)).rep ≅ X :=
  SimpleClass.mapRepIso E.inverse (SimpleClass.of Y) ≪≫
    E.inverse.mapIso (SimpleClass.repOfIso Y ≪≫ e.symm) ≪≫ (E.unitIso.app X).symm

namespace SchurGenerators
section
variable {k I H : Type*} [Field k] [Category* H] [Preadditive H] [Linear k H]
    (d : SchurGenerators k I H)

/-- A finite sum of matrix coefficients through the generators reconstructs
every arrow out of `X`. -/
theorem hom_ext {X Y : H} {f g : X ⟶ Y}
    (h : ∀ (i : I) (a : d.obj i ⟶ X), a ≫ f = a ≫ g) : f = g := by
  obtain ⟨n,a,p,q,e⟩ := d.generate X
  rw [← Category.id_comp f, ← Category.id_comp g, ← e, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun t _ => by rw [Category.assoc, Category.assoc, h (a t)]

/-- The field as the endomorphism space of a generator. -/
def endEquiv (i : I) : k ≃ₗ[k] (d.obj i ⟶ d.obj i) :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End (d.obj i))) (d.scalars i)).toLinearEquiv ≪≫ₗ End.linearEquiv

/-- Each generating Hom space has dimension zero or one. -/
theorem hom_finite_pair (i j : I) : Module.Finite k (d.obj i ⟶ d.obj j) := by
  by_cases h : i = j
  · subst j
    exact Module.Finite.equiv (d.endEquiv i)
  · let : Subsingleton (d.obj i ⟶ d.obj j) := subsingleton_of_forall_eq 0 (d.orthogonal h)
    infer_instance

/-- The multiplicity spaces are automatically finite dimensional, including
when the family itself has infinitely many labels. -/
theorem hom_finite (i : I) (X : H) : Module.Finite k (d.obj i ⟶ X) := by
  obtain ⟨n,a,p,q,e⟩ := d.generate X
  let F : (d.obj i ⟶ X) →ₗ[k] (∀ t, d.obj i ⟶ d.obj (a t)) :=
    LinearMap.pi fun t => Linear.rightComp k (d.obj i) (p t)
  let (t : Fin n) := d.hom_finite_pair i (a t)
  apply FiniteDimensional.of_injective F
  intro f g h
  rw [← Category.comp_id f, ← Category.comp_id g, ← e, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ q t) (congrFun h t)

/-- Even for an infinite indexing type, each object has only finitely many
nonzero multiplicity spaces. -/
theorem finite_support (X : H) : {i : I | Nontrivial (d.obj i ⟶ X)}.Finite := by
  obtain ⟨n,a,p,q,e⟩ := d.generate X
  apply (Set.finite_range a).subset
  intro i hi
  by_contra outside
  have h (t : Fin n) : i ≠ a t := fun z => outside ⟨t,z.symm⟩
  let := (show Nontrivial (d.obj i ⟶ X) from hi)
  obtain ⟨f,nz⟩ := exists_ne (0 : d.obj i ⟶ X)
  apply nz
  rw [← Category.comp_id f, ← e, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [← Category.assoc, d.orthogonal (h t) (f ≫ p t), zero_comp]

/-- A family of linear maps on the multiplicities respects precomposition
with every morphism between generators, by orthogonality and scalarity. -/
theorem natural_on_generators {X Y : H}
    (a : ∀ i, (d.obj i ⟶ X) →ₗ[k] (d.obj i ⟶ Y))
    {i j : I} (u : d.obj i ⟶ d.obj j) (x : d.obj j ⟶ X) :
    u ≫ a j x = a i (u ≫ x) := by
  by_cases h : i = j
  · subst j
    obtain ⟨r, rfl⟩ := (d.endEquiv i).surjective u
    change (r • 𝟙 _) ≫ _ = a i ((r • 𝟙 _) ≫ x)
    simp
  · rw [d.orthogonal h u, zero_comp, zero_comp, map_zero]

/-- Every family of linear maps between multiplicity spaces is induced by
a unique morphism, constructed using a finite resolution of the identity. -/
theorem existsUnique_postcomp {X Y : H}
    (a : ∀ i, (d.obj i ⟶ X) →ₗ[k] (d.obj i ⟶ Y)) :
    ∃! f : X ⟶ Y, ∀ (i : I) (x : d.obj i ⟶ X), x ≫ f = a i x := by
  obtain ⟨n,v,p,q,e⟩ := d.generate X
  let f := ∑ t, p t ≫ a (v t) (q t)
  have h (i : I) (x : d.obj i ⟶ X) : x ≫ f = a i x := by
    calc
      x ≫ f = ∑ t, a i (x ≫ p t ≫ q t) := by
        unfold f
        rw [Preadditive.comp_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [← Category.assoc, d.natural_on_generators a, Category.assoc]
      _ = _ := by rw [← map_sum, ← Preadditive.comp_sum, e, Category.comp_id]
  exact ⟨f,h,fun g hg => d.hom_ext (fun i x => (hg i x).trans (h i x).symm)⟩
end

section
variable (k : Type*) [Field k] {I H C : Type*} [Category* H] [Preadditive H] [Linear k H]
    [Category* C] [Abelian C] [Linear k C]

/-- Pull the simple objects of a split semisimple category back through a
linear fully faithful functor whose image contains their representatives. -/
def ofFullyFaithful (J : H ⥤ C) [J.Additive] [J.Linear k] (ff : J.FullyFaithful)
    (X : I → H) (e : I ≃ SimpleClass C) (iso : ∀ i, J.obj (X i) ≅ (e i).rep)
    (split : IsSplit k C) (ss : ∀ Y : C, IsFiniteSemisimple Y) : SchurGenerators k I H where
  obj := X
  scalars i := (bijective_algebraMap_end_map_iff k J ff _).mp
    (bijective_algebraMap_end_of_iso (iso i).symm (split _))
  orthogonal {i j} ne f := by
    apply ff.map_injective
    rw [J.map_zero]
    by_contra h
    let : Simple (J.obj (X i)) := Simple.of_iso (iso i)
    let : Simple (J.obj (X j)) := Simple.of_iso (iso j)
    let := isIso_of_hom_simple h
    apply ne
    apply e.injective
    simpa using SimpleClass.of_eq_iff.mpr ⟨(iso i).symm ≪≫ asIso (J.map f) ≪≫ iso j⟩
  generate Y := by
    obtain ⟨n,V,hV,⟨b⟩⟩ := ss (J.obj Y)
    let (j : Fin n) := hV j
    let a (j : Fin n) := e.symm (SimpleClass.of (V j))
    let u (j : Fin n) : J.obj (X (a j)) ≅ V j :=
      iso (a j) ≪≫ eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply _)) ≪≫ SimpleClass.repOfIso _
    refine ⟨n,a,fun j => ff.preimage (b.hom ≫ biproduct.π V j ≫ (u j).inv),
      fun j => ff.preimage ((u j).hom ≫ biproduct.ι V j ≫ b.inv), ff.map_injective ?_⟩
    simp only [J.map_sum, J.map_comp, ff.map_preimage, J.map_id, Category.assoc,
      Iso.inv_hom_id_assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) b.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

end

universe u
section
variable {k I : Type u} [Field k] {H : Type*} [Category.{u} H] [Preadditive H] [Linear k H]
    (d : SchurGenerators k I H)

/-- The multiplicity functor, acting by postcomposition on each
`Hom(Sᵢ,X)`. It is defined before any direct sums have been adjoined. -/
def multiplicities : H ⥤ GradedVec k I where
  obj X := ⟨Discrete.functor (fun i => ModuleCat.of k (d.obj i ⟶ X)),
    d.finite_support X, fun i => d.hom_finite i X⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun i =>
    ModuleCat.ofHom (Linear.rightComp k (d.obj i.as) f))
  map_comp f g := by ext i a; exact (Category.assoc _ f g).symm

instance : d.multiplicities.Additive where
  map_add := by intros; ext i a; exact Preadditive.comp_add _ _ _ _ _ _

instance : d.multiplicities.Linear k where
  map_smul f a := by ext i x; exact Linear.comp_smul _ _ _ _ _ _

/-- The generator `Sᵢ` has multiplicity space `k` at `i` and zero elsewhere. -/
def generatorIso (i : I) : d.multiplicities.obj (d.obj i) ≅ GradedVec.line k i := by
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨j⟩
  by_cases h : i = j
  · subst j
    exact (d.endEquiv i).symm.toModuleIso ≪≫ (GradedVec.lineSelf k i).symm
  · let : Subsingleton (d.obj j ⟶ d.obj i) := subsingleton_of_forall_eq 0 (d.orthogonal (Ne.symm h))
    let := GradedVec.line_off k h
    exact (LinearEquiv.ofSubsingleton (R := k) (d.obj j ⟶ d.obj i)
      ((GradedVec.eval k j).obj (GradedVec.line k i))).toModuleIso

/-- The multiplicity functor is fully faithful on the original category. -/
def fullyFaithful : d.multiplicities.FullyFaithful := by
  let F := d.multiplicities
  suffices ∀ X Y, Function.Bijective (F.map (X := X) (Y := Y)) from
    ((Functor.FullyFaithful.nonempty_iff_map_bijective F).mpr this).some
  intro X Y
  constructor
  · intro f g h
    apply d.hom_ext
    intro i x
    exact congrArg (fun t : F.obj X ⟶ F.obj Y => ((GradedVec.eval k i).map t).hom x) h
  · intro t
    let a (i : I) : (d.obj i ⟶ X) →ₗ[k] (d.obj i ⟶ Y) := ((GradedVec.eval k i).map t).hom
    obtain ⟨f,h,_⟩ := d.existsUnique_postcomp a
    exact ⟨f, by ext i x; exact h i.as x⟩

/-- A homogeneous basis expresses a graded space as a sum of multiplicity
spaces. The sum is taken in the target, so the source need not have sums. -/
theorem exists_biproduct_multiplicities (X : GradedVec k I) :
    ∃ (n : ℕ) (a : Fin n → H), Nonempty ((⨁ fun i => d.multiplicities.obj (a i)) ≅ X) := by
  let := Fintype.ofFinite (GradedVec.BasisIndex k X)
  let b := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
  exact ⟨_, fun i => d.obj (b i).1, ⟨biproduct.mapIso (fun i => d.generatorIso (b i).1) ≪≫
    (GradedVec.homogeneousBasisIso k X b).symm⟩⟩

end

variable {k I : Type u} [Field k] {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    (d : SchurGenerators k I H)

/-- The additive envelope is equivalent to graded vector spaces by
`(Xₜ)ₜ ↦ (⨁ₜ Hom(Sᵢ,Xₜ))ᵢ`. A homogeneous basis gives essential surjectivity. -/
def gradedEquivalence : Mat_ H ≌ GradedVec k I :=
  AdditiveEnvelope.equivalenceOfGenerators d.multiplicities d.fullyFaithful
    d.exists_biproduct_multiplicities

instance : d.gradedEquivalence.functor.Additive :=
  inferInstanceAs (Mat_.lift d.multiplicities).Additive

instance : d.gradedEquivalence.functor.Linear k :=
  inferInstanceAs ((Mat_.lift d.multiplicities).Linear k)

/-- The equivalence takes the singleton matrix `[Sᵢ]` to the line in degree `i`. -/
def gradedEmbeddingIso (i : I) :
    d.gradedEquivalence.functor.obj ((Mat_.embedding H).obj (d.obj i)) ≅ GradedVec.line k i :=
  (Mat_.embeddingLiftIso d.multiplicities).app (d.obj i) ≪≫ d.generatorIso i

/-- The label set `I` parametrizes the simple objects of `Mat_ H`. -/
def simpleEquiv : I ≃ SimpleClass (Mat_ H) :=
  (GradedVec.simpleClassEquiv k).trans (SimpleClass.equivOfEquivalence d.gradedEquivalence).symm

/-- The representative chosen by `SimpleClass` at `i` is isomorphic to `[Sᵢ]`. -/
def repIso (i : I) : (d.simpleEquiv i).rep ≅ (Mat_.embedding H).obj (d.obj i) :=
  SimpleClass.inverseRepIso d.gradedEquivalence (d.gradedEmbeddingIso i)

/-- Singleton matrices `[Sᵢ]` are simple in the additive envelope. -/
theorem simple_embedding (i : I) : Simple ((Mat_.embedding H).obj (d.obj i)) :=
  Simple.of_iso (d.repIso i).symm

/-- The label of a singleton matrix is its original index. -/
theorem simpleEquiv_apply (i : I) :
    d.simpleEquiv i = @SimpleClass.of _ _ _ ((Mat_.embedding H).obj (d.obj i)) (d.simple_embedding i) := by
  let := d.simple_embedding i
  exact (d.simpleEquiv i).of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ⟨d.repIso i⟩)

/-- Every simple matrix is isomorphic to a singleton `[Sᵢ]`. -/
theorem exists_iso_embedding (X : Mat_ H) [Simple X] :
    ∃ i, Nonempty ((Mat_.embedding H).obj (d.obj i) ≅ X) := by
  obtain ⟨i, e⟩ := d.simpleEquiv.surjective (SimpleClass.of X)
  exact ⟨i, ⟨(d.repIso i).symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫ SimpleClass.repOfIso X⟩⟩

/-- The abelian structure on `Mat_ H` uses its original matrix addition. -/
@[instance_reducible] def abelian : Abelian (Mat_ H) :=
  abelianOfEquivalence d.gradedEquivalence.functor

/-- A finite set of labels gives a finite abelian category. -/
theorem finiteAbelian [Finite I] : letI := d.abelian; FiniteAbelianCategory k (Mat_ H) := by
  let := d.abelian
  exact FiniteAbelianCategory.ofLinearEquivalence k d.gradedEquivalence

/-- Every formal sum splits into a finite sum of simple objects. -/
theorem semisimple : letI := d.abelian; ∀ X : Mat_ H, IsFiniteSemisimple X := by
  let := d.abelian
  exact isFiniteSemisimple_of_equivalence d.gradedEquivalence (GradedVec.semisimple k)

/-- Every simple matrix has scalar endomorphisms `End(X) ≃ k`, over the original field. -/
theorem split : letI := d.abelian; IsSplit k (Mat_ H) := by
  let := d.abelian
  intro X hX
  obtain ⟨i,⟨e⟩⟩ := d.exists_iso_embedding X
  exact bijective_algebraMap_end_of_iso e
    ((bijective_algebraMap_end_map_iff k (Mat_.embedding H)
      (Functor.FullyFaithful.ofFullyFaithful _) _).mpr (d.scalars i))

/-- Even when `I` is infinite, the envelope has finite lengths and finite-dimensional Hom spaces. -/
theorem locallyFinite : letI := d.abelian; LocallyFinite k (Mat_ H) := by
  let := d.abelian
  exact LocallyFinite.of_split_semisimple k d.split d.semisimple

end SchurGenerators
end CatLib
