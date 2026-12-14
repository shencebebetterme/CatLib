module

public import CatLib.TensorCategory.Ribbon.Alcove
public import CatLib.TensorCategory.Ribbon.Quotient
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The trace quotient of the tilting subcategory

For BK §3.3, the ambient category of representations is abelian but the
full subcategory of tilting modules need only be additive. The restriction
of the trace to a full subcategory gives the same test for negligibility.
We use this to compute endomorphisms and resolutions of identities in
the ambient quotient while keeping only tilting objects as sources.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace CyclicTrace
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) (P : ObjectProperty C)

/-- Restrict the trace to the full subcategory on `P`, by `f ↦ tr (ι.map f)`. -/
def restrict : CyclicTrace k P.FullSubcategory V where
  tr X := (t.tr X.obj).comp (P.ι.mapLinearMap k)
  cyclic f g := t.cyclic f.hom g.hom

/-- Fullness makes the two closure tests equivalent, as every return
arrow in the ambient category lifts to the full subcategory. -/
theorem restrict_relation_iff {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (t.restrict P).relation f g ↔ t.relation f.hom g.hom :=
  ⟨fun h a => h (ObjectProperty.homMk a), fun h a => h a.hom⟩

/-- The inclusion of the quotients sends `[f]` to `[ι.map f]`. -/
def quotientInclusion : (t.restrict P).Quot ⥤ t.Quot :=
  CategoryTheory.Quotient.lift _ (P.ι ⋙ t.project) fun _ _ f g h =>
    CategoryTheory.Quotient.sound _ ((t.restrict_relation_iff P f g).mp h)

instance : (t.quotientInclusion P).Additive where
  map_add := by rintro _ _ ⟨f⟩ ⟨g⟩; rfl

instance : (t.quotientInclusion P).Linear k where
  map_smul := by rintro _ _ ⟨f⟩ _; rfl

instance : (t.quotientInclusion P).Full where
  map_surjective := by
    rintro X Y ⟨f⟩
    exact ⟨(t.restrict P).project.map (X := X.as) (Y := Y.as) (ObjectProperty.homMk f), rfl⟩

instance : (t.quotientInclusion P).Faithful where
  map_injective := by
    rintro X Y ⟨f⟩ ⟨g⟩ h
    exact CategoryTheory.Quotient.sound _ ((t.restrict_relation_iff P f g).mpr
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp h))

instance [MonoidalCategory C] [P.IsMonoidal] [TensorStable t.relation] :
    TensorStable (t.restrict P).relation where
  left X _ _ {f g} h := (t.restrict_relation_iff P _ _).mpr
    (TensorStable.left X.obj ((t.restrict_relation_iff P f g).mp h))
  right _ _ {f g} X h := (t.restrict_relation_iff P _ _).mpr
    (TensorStable.right X.obj ((t.restrict_relation_iff P f g).mp h))

end CyclicTrace

namespace AlcoveData
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type*} {r : RibbonStructure C} (d : AlcoveData r Λ)

local notation "t" => r.toBraidingTwist.toPivotal.cyclicTrace ℂ

/-- Objects of the full subcategory to which the trace is restricted. -/
abbrev family : ObjectProperty C := d.tilting

/-- Tilting modules modulo the radical of the pairing `(f,g) ↦ tr (f ≫ g)`. -/
abbrev Quotient := ((t).restrict d.family).Quot

/-- Membership of the alcove modules and uniqueness of their highest
weights up to isomorphism. -/
structure Labels : Prop where
  mem : ∀ i : Subtype d.inside, d.tilting (d.T i)
  unique : ∀ i j : Subtype d.inside, Nonempty (d.T i ≅ d.T j) → i = j

/-- The image of the indecomposable `T i` for an inside label `i`. -/
abbrev line (h : d.Labels) (i : Subtype d.inside) : d.Quotient :=
  ((t).restrict d.family).project.obj ⟨d.T i, h.mem i⟩

/-- The projected identity resolves through the alcove labels. The second
summand in `split` contributes zero because its identity is negligible. -/
theorem resolve {X : C} (hx : d.tilting X) :
    ∃ (n : ℕ) (a : Fin n → Subtype d.inside)
      (p : ∀ j, (t).project.obj X ⟶ (t).project.obj (d.T (a j)))
      (q : ∀ j, (t).project.obj (d.T (a j)) ⟶ (t).project.obj X),
      ∑ j, p j ≫ q j = 𝟙 ((t).project.obj X) := by
  obtain ⟨I, _, a, Z, ha, hZ, ⟨e⟩⟩ := d.split hx
  let A (i : I) := d.T (a i)
  let u := e.hom ≫ biprod.fst
  let v := biprod.inl ≫ e.inv
  have hz := (isZero_project_iff_negligible ℂ r Z).mpr hZ
  have eq : (t).project.map (u ≫ v) = 𝟙 ((t).project.obj X) := by
    have total : u ≫ v + (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 X := by
      dsimp only [u,v]
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc,
        ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total,
        Category.id_comp, Iso.hom_inv_id]
    rw [← (t).project.map_id, ← total, (t).project.map_add,
      (t).project.map_comp (e.hom ≫ biprod.snd),
      hz.eq_zero_of_src ((t).project.map (biprod.inr ≫ e.inv)), comp_zero, add_zero]
  let p (i : I) := (t).project.map (u ≫ biproduct.π A i)
  let q (i : I) := (t).project.map (biproduct.ι A i ≫ v)
  let b := (Fintype.equivFin I).symm
  refine ⟨_, fun j => ⟨a (b j), ha _⟩, fun j => p (b j), fun j => q (b j),
    (b.sum_comp fun i => p i ≫ q i).trans ?_⟩
  simp only [p, q, ← (t).project.map_comp, ← (t).project.map_sum, Category.assoc,
    ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π A _) (biproduct.ι A _) v]
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, eq]

/-- In the quotient the alcove modules form orthogonal Schur generators.
They need only be indecomposable in the ambient representation category. -/
def generators (h : d.Labels) : SchurGenerators ℂ (Subtype d.inside) d.Quotient where
  obj := d.line h
  scalars i := (bijective_algebraMap_end_map_iff ℂ ((t).quotientInclusion d.family)
    (Functor.FullyFaithful.ofFullyFaithful _) _).mp ((t).scalars (X := d.T i)
      ⟨d.indec i, fun z => (d.vanishes i).mp z i.property⟩)
  orthogonal {i j} ne f := by
    let J := (t).quotientInclusion d.family
    apply J.map_injective
    rw [J.map_zero]
    obtain ⟨g,hg⟩ := (t).project.map_surjective (X := d.T i) (Y := d.T j) (J.map f)
    exact hg.symm.trans (((t).map_zero_iff g).mpr (((t).mem_radical_iff (d.indec i)
      (LocallyFinite.finite_length (k := ℂ) _) (d.indec j) g).mpr
        (.inr fun iso => ne (h.unique _ _ ⟨asIso g⟩))))
  generate X := by
    let J := (t).quotientInclusion d.family
    obtain ⟨n,a,p,q,eq⟩ := d.resolve X.as.property
    refine ⟨n, a, fun i => J.preimage (p i), fun i => J.preimage (q i), J.map_injective ?_⟩
    simp only [J.map_sum, J.map_comp, J.map_preimage, J.map_id]
    exact eq

end AlcoveData

namespace AlcoveData

variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C} (d : AlcoveData r Λ)
  [HasFiniteBiproducts d.family.FullSubcategory] (h : d.Labels)

/-- The multiplicity spaces `Hom([T i], X)` give a linear equivalence with
finite-dimensional vector spaces graded by the open alcove. -/
def gradedEquivalence : d.Quotient ≌ GradedVec ℂ (Subtype d.inside) :=
  (Mat_.equivalenceSelfOfHasFiniteBiproducts d.Quotient).symm.trans
    (d.generators h).gradedEquivalence

instance : (d.gradedEquivalence h).functor.Additive :=
  inferInstanceAs (Mat_.embedding d.Quotient ⋙ (d.generators h).gradedEquivalence.functor).Additive

instance : (d.gradedEquivalence h).functor.Linear ℂ :=
  inferInstanceAs ((Mat_.embedding d.Quotient ⋙ (d.generators h).gradedEquivalence.functor).Linear ℂ)

/-- The simples of the quotient correspond to inside weights, without repetition. -/
def simpleEquiv : Subtype d.inside ≃ SimpleClass d.Quotient :=
  (d.generators h).simpleEquiv.trans
    (SimpleClass.equivOfEquivalence (Mat_.equivalenceSelfOfHasFiniteBiproducts d.Quotient))

/-- The simple representative at `i` is the image of the tilting module `T i`. -/
def repIso (i : Subtype d.inside) : (d.simpleEquiv h i).rep ≅ d.line h i :=
  let e := Mat_.equivalenceSelfOfHasFiniteBiproducts d.Quotient
  SimpleClass.mapRepIso e.functor ((d.generators h).simpleEquiv i) ≪≫
    e.functor.mapIso ((d.generators h).repIso i) ≪≫ e.counitIso.app _

/-- The quotient acquires an abelian structure from the equivalence,
retaining the original addition on classes of morphisms. -/
@[instance_reducible] def abelian : Abelian d.Quotient := by
  letI : HasFiniteProducts d.Quotient :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (d.gradedEquivalence h).functor⟩
  exact abelianOfEquivalence (d.gradedEquivalence h).functor

/-- Every projected tilting object is a finite sum of simple objects. -/
theorem semisimple : letI := d.abelian h; ∀ X : d.Quotient, IsFiniteSemisimple X := by
  let := d.abelian h
  exact isFiniteSemisimple_of_equivalence (d.gradedEquivalence h) (GradedVec.semisimple ℂ)

variable [d.family.IsMonoidal]
local notation "t" => r.toBraidingTwist.toPivotal.cyclicTrace ℂ

omit [LocallyFinite ℂ C] [HasFiniteBiproducts d.family.FullSubcategory] in
/-- Closing a scalar on the unit preserves that scalar, so projection
preserves the identification `End(𝟙) ≃ ℂ`. -/
theorem unit_scalars :
    Function.Bijective (algebraMap ℂ (End (𝟙_ d.Quotient))) := by
  apply (bijective_algebraMap_end_map_iff ℂ ((t).quotientInclusion d.family)
    (Functor.FullyFaithful.ofFullyFaithful _) _).mp
  apply r.ribbonQuotient_unit_scalars ℂ
  let U := 𝟙_ C
  have ne : 𝟙 U ≠ 0 := by
    intro z
    obtain ⟨f,hf⟩ := d.scalar.surjective 1
    have eq : f = 0 := by rw [← Category.id_comp f, z, zero_comp]
    exact one_ne_zero (hf.symm.trans ((congrArg d.scalar eq).trans (map_zero _)))
  have : Nontrivial (End U) := nontrivial_of_ne 1 0 fun e => ne (congrArg End.asHom e)
  refine ⟨(algebraMap ℂ _).injective, fun f => ?_⟩
  refine ⟨d.scalar f.asHom / d.scalar (𝟙 U), End.ext (d.scalar.injective ?_)⟩
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ (by simpa using ne)

/-- BK 3.3.19. A rigid monoidal tilting family with finitely many
alcove labels gives a fusion category on the actual trace quotient. -/
@[instance_reducible] def fusion [RigidCategory d.family.FullSubcategory]
    [Finite (Subtype d.inside)] : FusionCategory ℂ d.Quotient := by
  letI := d.abelian h
  letI : Finite (SimpleClass d.Quotient) := Finite.of_equiv _ (d.simpleEquiv h)
  let F := (d.gradedEquivalence h).functor
  letI : IsMultitensorCategory ℂ d.Quotient := {
    hom_finite := fun _ _ => FiniteDimensional.of_injective (F.mapLinearMap ℂ) F.map_injective
    finite_length := fun X => (d.semisimple h X).hasFiniteLength }
  letI := IsFusionCategory.ofSemisimple ℂ d.Quotient (d.semisimple h) d.unit_scalars
  exact FusionCategory.ofExisting ℂ d.Quotient

end AlcoveData
end CatLib
end
