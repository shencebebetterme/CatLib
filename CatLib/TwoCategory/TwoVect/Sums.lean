/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:11:26 +08:00
-/
module

public import CatLib.TwoCategory.Sums
public import CatLib.TwoCategory.Generator
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.TwoCategory.TwoVect.Rank

/-! # Object-level direct sums in 2Vect

Finite tuples form the product category. Its projections provide a
bicategorical product. Their left adjoints give a coproduct by taking
mates, and we check the diagonal and zero composites on the tuples.

Over an algebraically closed field each object is a direct sum of
copies of vector spaces. We classify the possible numbers of summands,
and show that a 2-vector space generates exactly when its rank is positive.
See Douglas and Reutter, *Fusion 2-categories and a state-sum invariant
for 4-manifolds*, §§1.2–1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits

section Mates
open Bicategory

/-- Product projections with left adjoints give a coproduct in any
bicategory with adjoints. Conjugation turns the restriction maps on
2-cells into the projection maps in the reverse direction. -/
theorem ProductCone.couniversal_of_adjoints {B : Type*} [Bicategory B] [HasAdjoints B]
    {ι : Type*} {D : ι → B} {P : B} (p : ProductCone D P) {j : ∀ i, D i ⟶ P}
    (a : ∀ i, Bicategory.Adjunction (j i) (p.π i)) (Z : B) :
    (restrict j Z).IsEquivalence := by
  let {X Y : B} (f : X ⟶ Y) := HasAdjoints.isLeftAdjoint f
  let {X Y : B} (f : X ⟶ Y) := HasAdjoints.isRightAdjoint f
  let b (f : P ⟶ Z) := Bicategory.Adjunction.ofIsLeftAdjoint f
  refine {
    faithful := ⟨fun {f g α β} h => ?_⟩
    full := ⟨fun {f g} w => ?_⟩
    essSurj := ⟨fun f => ?_⟩ }
  · apply (conjugateEquiv (b g) (b f)).injective
    apply p.hom_ext
    intro i
    rw [← conjugateEquiv_whiskerLeft (a i), ← conjugateEquiv_whiskerLeft (a i)]
    exact congrArg _ (congrFun h i)
  · let v := fun i => conjugateEquiv ((a i).comp (b g)) ((a i).comp (b f)) (w i)
    obtain ⟨u, hu, _⟩ := p.existsUnique_cell v
    refine ⟨(conjugateEquiv (b g) (b f)).symm u, funext fun i => ?_⟩
    apply (conjugateEquiv ((a i).comp (b g)) ((a i).comp (b f))).injective
    change conjugateEquiv _ _ (j i ◁ _) = v i
    rw [Bicategory.conjugateEquiv_whiskerLeft, Equiv.apply_symm_apply]
    exact hu i
  · let r i := rightAdjoint (f i)
    let l := leftAdjoint (p.lift r)
    refine ⟨l, ⟨Pi.isoMk fun i => ?_⟩⟩
    exact (conjugateIsoEquiv (Bicategory.Adjunction.ofIsLeftAdjoint (f i))
      ((a i).comp (Bicategory.Adjunction.ofIsRightAdjoint (p.lift r)))).symm
        (p.liftπ r i).symm

variable {B : Type*} [Bicategory B] {P Q : B}

/-- Postcomposition with an object equivalence is a local equivalence. -/
def postcompEquivalence (e : Bicategory.Equivalence P Q) (Z : B) :
    CategoryTheory.Equivalence (Z ⟶ P) (Z ⟶ Q) :=
  CategoryTheory.Equivalence.mk (postcomp Z e.hom) (postcomp Z e.inv)
    ((rightUnitorNatIso Z P).symm ≪≫ (postcomposing Z P P).mapIso e.unit ≪≫
      (associatorNatIsoLeft Z e.hom e.inv).symm)
    (associatorNatIsoLeft Z e.inv e.hom ≪≫ (postcomposing Z Q Q).mapIso e.counit ≪≫
      rightUnitorNatIso Z Q)

/-- Precomposition with the inverse equivalence is a local equivalence. -/
def precompInvEquivalence (e : Bicategory.Equivalence P Q) (Z : B) :
    CategoryTheory.Equivalence (P ⟶ Z) (Q ⟶ Z) :=
  CategoryTheory.Equivalence.mk (precomp Z e.inv) (precomp Z e.hom)
    ((leftUnitorNatIso P Z).symm ≪≫ (precomposing P P Z).mapIso e.unit ≪≫
      associatorNatIsoRight e.hom e.inv Z)
    ((associatorNatIsoRight e.inv e.hom Z).symm ≪≫ (precomposing Q Q Z).mapIso e.counit ≪≫
      leftUnitorNatIso Q Z)

variable {ι : Type*} {D : ι → B}

/-- Projection and inclusion across a change of apex have the same
composite, up to the counit and bicategory constraints. -/
def DirectSum.compositeIso (s : DirectSum D Q) (e : Bicategory.Equivalence P Q) (i j : ι) :
    (s.ι₀ i ≫ e.inv) ≫ e.hom ≫ s.π j ≅ s.ι₀ i ≫ s.π j :=
  (α_ _ _ _) ≪≫ (s.ι₀ i ◁ᵢ ((α_ _ _ _).symm ≪≫ e.counit ▷ᵢ s.π j ≪≫ λ_ _))

/-- Both universal properties and the diagonal relations are invariant
under equivalence of the apex. -/
def DirectSum.transport (s : DirectSum D Q) (e : Bicategory.Equivalence P Q) :
    DirectSum D P where
  π i := e.hom ≫ s.π i
  ι₀ i := s.ι₀ i ≫ e.inv
  universal Z := by
    let := s.universal Z
    have t : (postcompEquivalence e Z).functor ⋙ project s.π Z ≅
        project (D := D) (fun i => e.hom ≫ s.π i) Z :=
      NatIso.pi' (fun i => associatorNatIsoLeft Z e.hom (s.π i))
    exact Functor.isEquivalence_of_iso t
  couniversal Z := by
    let := s.couniversal Z
    have t : (precompInvEquivalence e Z).functor ⋙ restrict s.ι₀ Z ≅
        restrict (D := D) (fun i => s.ι₀ i ≫ e.inv) Z :=
      NatIso.pi' (fun i => (associatorNatIsoRight (s.ι₀ i) e.inv Z).symm)
    exact Functor.isEquivalence_of_iso t
  diagonal i := s.compositeIso e i i ≪≫ s.diagonal i
  offDiagonal i j h := (s.offDiagonal i j h).of_iso (s.compositeIso e i j)

end Mates

namespace TwoVect
open DeligneTensorProduct
open scoped ZeroObject
universe u
variable {k : Type u} [Field k] {ι : Type} [Finite ι]

section Tuples
variable (D : ι → TwoVect.{u,u+1} k)

/-- The underlying category of tuples of objects. -/
abbrev Tuples := ∀ i, (D i).carrier

local instance tuplePreadditive : Preadditive (Tuples D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

local instance tupleLinear : Linear k (Tuples D) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

variable (k) (J : ι → Type u) [∀ i, Finite (J i)]

/-- Assemble a dependent family of graded spaces by disjoint union of grades. -/
def assembleSigma : (∀ i, GradedVec k (J i)) ⥤ GradedVec k (Σ i, J i) where
  obj V := ⟨Discrete.functor (fun p => (V p.1).obj.obj ⟨p.2⟩),
    Set.toFinite _, fun p => (V p.1).property.2 p.2⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun p => (f p.as.1).hom.app ⟨p.as.2⟩)
  map_id _ := by apply ObjectProperty.hom_ext; apply NatTrans.ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply NatTrans.ext; rfl

/-- Restriction to each fibre is inverse to assembly. -/
def sigmaEquivalence : (∀ i, GradedVec k (J i)) ≌ GradedVec k (Σ i, J i) := by
  let A := assembleSigma k J
  letI : A.Faithful := ⟨fun {V W f g} h => by
    funext i
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext j
    exact congrArg (fun t : A.obj V ⟶ A.obj W => t.hom.app ⟨⟨i,j.as⟩⟩) h⟩
  letI : A.Full := ⟨fun {V W} h => by
    refine ⟨fun i => ObjectProperty.homMk (Discrete.natTrans fun j => h.hom.app ⟨⟨i,j.as⟩⟩), ?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    rfl⟩
  letI : A.EssSurj := ⟨fun W => by
    let V (i : ι) : GradedVec k (J i) :=
      ⟨Discrete.functor (fun j => W.obj.obj ⟨⟨i,j⟩⟩),
        Set.toFinite _, fun j => W.property.2 ⟨i,j⟩⟩
    refine ⟨V, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact Discrete.natIso (fun p => Iso.refl (W.obj.obj p))⟩
  letI : A.IsEquivalence := {}
  exact A.asEquivalence

variable {k} [IsAlgClosed k]

/-- Simple labels of the summands together label the graded model for tuples. -/
def tupleEquivalence : Tuples D ≌ GradedVec k (Σ i, simpleLabels.{u} (D i)) :=
  (Equivalence.pi (fun i => SimpleClass.gradedEquivalence (labels (D i))
    (split_of_isAlgClosed (D i) k) (D i).semisimple)).trans (sigmaEquivalence k _)

local instance tupleAdditive : (tupleEquivalence D).functor.Additive where
  map_add {X Y f g} := by ext i a; exact Preadditive.comp_add _ _ _ _ _ _

local instance tupleFunctorLinear : (tupleEquivalence D).functor.Linear k where
  map_smul _ _ := by ext i a; exact Linear.comp_smul _ _ _ _ _ _

local instance tupleAbelian : Abelian (Tuples D) := by
  letI : HasFiniteProducts (Tuples D) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (tupleEquivalence D).functor⟩
  exact abelianOfEquivalence (tupleEquivalence D).functor

/-- A finite tuple of 2-vector spaces is a 2-vector space. -/
def sum : TwoVect.{u,u+1} k := by
  letI := FiniteAbelianCategory.ofLinearEquivalence k (tupleEquivalence D)
  exact of k (Tuples D)
    (isFiniteSemisimple_of_equivalence (tupleEquivalence D) (GradedVec.semisimple k))

/-- The rank of the sum is the sum of the ranks, including the empty family. -/
@[simp] theorem rank_sum [Fintype ι] : rank (sum D) = ∑ i, rank (D i) := by
  refine (Nat.card_congr (SimpleClass.equivOfEquivalence (tupleEquivalence D))).trans ?_
  refine (Nat.card_congr (GradedVec.simpleClassEquiv k).symm).trans ?_
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Nat.card_congr (labels (D i))

/-- The coordinate projection is a linear functor. -/
def projection (i : ι) : sum D ⟶ D i := by
  let P : (sum D).carrier ⥤ (D i).carrier := Pi.eval (fun j => (D j).carrier) i
  letI : P.Additive := ⟨rfl⟩
  letI : P.Linear k := ⟨fun _ _ => rfl⟩
  exact homOf P

/-- Form the tuple of a family of 1-cells with common domain. -/
def tupleHom {Z : TwoVect.{u,u+1} k} (F : ∀ i, Z ⟶ D i) : Z ⟶ sum D := by
  let T : Z.carrier ⥤ (sum D).carrier :=
    Functor.pi' (C := fun i => (D i).carrier) fun i => (F i).obj
  letI : T.Additive := ⟨fun {A B f g} => funext fun i => (F i).obj.map_add⟩
  letI : T.Linear k := ⟨fun f r => funext fun i => (F i).obj.map_smul r f⟩
  exact homOf T

/-- The comparison to a family of hom categories is an equivalence on
both functors and natural transformations. -/
def productCone : ProductCone D (sum D) where
  π := projection D
  universal Z := by
    refine {
      faithful := ⟨fun {F G η θ} h => ?_⟩
      full := ⟨fun {F G} η => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
    · apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext A i
      exact congrArg (fun t : F ≫ projection D i ⟶ G ≫ projection D i => t.hom.app A)
        (congrFun h i)
    · refine ⟨cell (F := F) (G := G) ?_, ?_⟩
      · exact NatTrans.pi' (C := fun i => (D i).carrier) (fun i => (η i).hom)
      · rfl
    · exact ⟨tupleHom D F, ⟨Pi.isoMk (fun i => Iso.refl (F i))⟩⟩

/-- Choose the inclusion by the left adjoint of projection. -/
def inclusionData (i : ι) :
    Σ I : D i ⟶ sum D, CategoryTheory.Adjunction I.obj (projection D i).obj := by
  let P := (projection D i).obj
  letI : P.IsRightAdjoint := Semisimple.isRightAdjoint k P (sum D).semisimple
  let a := Adjunction.ofIsRightAdjoint P
  let U := P.leftAdjoint
  letI : U.IsLeftAdjoint := a.isLeftAdjoint
  exact ⟨⟨U, inferInstanceAs (PreservesFiniteColimits U), ModuleAdjunction.leftAdjoint_kLinear k a⟩, a⟩

/-- The inclusion is left adjoint to the matching projection. -/
def inclusion (i : ι) : D i ⟶ sum D := (inclusionData D i).1

/-- The bicategorical adjunction uses the ordinary adjunction on tuples. -/
def inclusionAdjunction (i : ι) : Bicategory.Adjunction (inclusion D i) (projection D i) :=
  adjunction (inclusionData D i).2

/-- Projection onto a coordinate is surjective on objects and full.
Thus precomposing with the unit induces a bijection on every hom set. -/
theorem inclusion_unit_isIso (i : ι) : IsIso (inclusionData D i).2.unit := by
  classical
  let P := (projection D i).obj
  let a := (inclusionData D i).2
  have obj : Function.Surjective P.obj := fun V => by
    let W : Tuples D := fun j => 0
    exact ⟨Function.update W i V, Function.update_self _ _ _⟩
  have full (X Y : (sum D).carrier) : Function.Surjective (P.map (X := X) (Y := Y)) := by
    intro f
    let z : ∀ j, X j ⟶ Y j := fun _ => 0
    exact ⟨Function.update z i f, Function.update_self _ _ _⟩
  let (X : (D i).carrier) : IsIso (a.unit.app X) := by
    apply isIso_of_coyoneda_map_bijective
    intro Y
    obtain ⟨W, rfl⟩ := obj Y
    constructor
    · intro f g h
      obtain ⟨f, rfl⟩ := full ((inclusion D i).obj.obj X) W f
      obtain ⟨g, rfl⟩ := full ((inclusion D i).obj.obj X) W g
      exact congrArg P.map ((a.homEquiv X W).injective h)
    · intro f
      exact ⟨P.map ((a.homEquiv X W).symm f), (a.homEquiv X W).apply_symm_apply f⟩
  exact NatIso.isIso_of_isIso_app a.unit

/-- Projecting an inclusion back to the same summand recovers the identity. -/
def inclusionProjection (i : ι) : inclusion D i ≫ projection D i ≅ 𝟙 (D i) := by
  letI := inclusion_unit_isIso D i
  exact ObjectProperty.isoMk _ (asIso (inclusionData D i).2.unit).symm

/-- The identity of an included tuple equals its coordinate idempotent,
since its image under adjunction only reads that coordinate. -/
theorem offDiagonal (i j : ι) (h : i ≠ j) :
    IsZero (inclusion D i ≫ projection D j) := by
  classical
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  let V : Tuples D := (inclusion D i).obj.obj X
  let e : V ⟶ V := fun t => if i = t then 𝟙 _ else 0
  have he : 𝟙 V = e := by
    apply ((inclusionData D i).2.homEquiv X V).injective
    change _ ≫ 𝟙 (V i) = _ ≫ (if i = i then 𝟙 (V i) else 0)
    rw [ite_eq_left rfl]
  exact (congrFun he j).trans (ite_eq_right h)

/-- A direct sum in the sense of the two universal properties and the
matrix relations on inclusions and projections. -/
def directSum : DirectSum D (sum D) where
  toProductCone := productCone D
  ι₀ := inclusion D
  couniversal := (productCone D).couniversal_of_adjoints (j := inclusion D) (inclusionAdjunction D)
  diagonal := inclusionProjection D
  offDiagonal := offDiagonal D

/-- In particular, all finite sums required for Cauchy completeness exist. -/
theorem hasFiniteSums : HasFiniteSums (TwoVect.{u,u+1} k) :=
  fun _ E => ⟨sum E, ⟨directSum E⟩⟩

/-- An arbitrary 2-vector space realizes the sum precisely when its rank
is the total rank. The converse transports the actual tuple cone. -/
theorem directSum_iff_rank [Fintype ι] (A : TwoVect.{u,u+1} k) :
    Nonempty (DirectSum D A) ↔ rank A = ∑ i, rank (D i) := by
  rw [← rank_sum D, ← equivalent_iff_rank_eq]
  exact ⟨fun ⟨s⟩ => ⟨s.toProductCone.unique (productCone D)⟩,
    fun ⟨e⟩ => ⟨(directSum D).transport e⟩⟩

/-- Multiplicity of the simple object in any decomposition into copies
of vector spaces. -/
theorem copies_vect_iff (A : TwoVect.{u,u+1} k) (n : ℕ) :
    Nonempty (DirectSum (fun _ : Fin n => vect k) A) ↔ rank A = n := by
  rw [directSum_iff_rank]
  simp

/-- Each object is a direct sum of one copy of vector spaces per simple
class. The certificate includes the inclusion and projection 1-cells,
the two universal properties and the Kronecker relations. -/
def decomposition (A : TwoVect.{u,u+1} k) : DirectSum (fun _ : Fin (rank A) => vect k) A :=
  Classical.choice ((copies_vect_iff A (rank A)).mpr rfl)

/-- In a decomposition into simple objects, the number of summands is
independent of the chosen decomposition. -/
theorem rank_of_simple_summands [Fintype ι] {A : TwoVect.{u,u+1} k}
    (s : DirectSum D A) (h : ∀ i, SimpleObject (D i)) : rank A = Fintype.card ι := by
  rw [(directSum_iff_rank D A).mp ⟨s⟩]
  simp [(fun i => (simple_iff_rank_one (D i)).mp (h i))]

/-- Each finite semisimple linear category decomposes into simple objects
of the bicategory, including the empty sum in rank zero. -/
theorem hasSimpleDecompositions : HasSimpleDecompositions (TwoVect.{u,u+1} k) :=
  fun A => ⟨rank A, fun _ => vect k, fun _ => simple_vect, ⟨decomposition A⟩⟩

/-- A singleton family meets all equivalence classes of simple objects. -/
theorem finiteSimpleObjects : FiniteSimpleObjects (TwoVect.{u,u+1} k) := by
  refine ⟨1, fun _ => vect k, fun _ => simple_vect, fun A h => ?_⟩
  obtain ⟨e⟩ := (simple_iff_equivalent_vect A).mp h
  exact ⟨0, ⟨reverse e⟩⟩

/-- A nonzero 1-cell exists between precisely the pairs of positive ranks. -/
theorem linked_iff_rank_pos (A B : TwoVect.{u,u+1} k) :
    Linked A B ↔ 0 < rank A ∧ 0 < rank B := by
  let := LocallyFiniteSemisimple.finite (k := k) A B
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A ⟶ B)
  constructor
  · rintro ⟨F, h⟩
    let := (LocallyFiniteSemisimple.semisimple (k := k) F).nonempty_simpleClass h
    have t : 0 < rank A * rank B := by rw [← rank_hom]; exact Nat.card_pos
    exact ⟨Nat.pos_of_mul_pos_right t, Nat.pos_of_mul_pos_left t⟩
  · rintro ⟨h,h'⟩
    have t : 0 < Nat.card (SimpleClass (A ⟶ B)) := by
      rw [rank_hom]
      exact Nat.mul_pos h h'
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp t).1
    exact ⟨i.rep, Simple.not_isZero _⟩

/-- The bicategory of 2-vector spaces has one component of simple objects. -/
theorem connected : Connected (TwoVect.{u,u+1} k) := by
  intro A B h h'
  rw [linked_iff_rank_pos, (simple_iff_rank_one _).mp h, (simple_iff_rank_one _).mp h']
  exact ⟨Nat.one_pos, Nat.one_pos⟩

/-- A 2-vector space generates if and only if its rank is positive.
For sufficiency, a nonzero 1-cell to a simple object has split counit.
For necessity, a zero-rank sum cannot condense onto vector spaces. -/
theorem generates_iff_rank_pos (A : TwoVect.{u,u+1} k) : Generates A ↔ 0 < rank A := by
  constructor
  · intro h
    obtain ⟨n, P, s, ⟨c⟩⟩ := h (vect k)
    have hf : ¬ IsZero c.f := fun hz => Simple.not_isZero (𝟙 (vect k))
      (IsZero.of_epi c.retraction.r ((Bicategory.precomp (vect k) c.g).map_isZero hz))
    have hp := ((linked_iff_rank_pos P (vect k)).mp ⟨c.f, hf⟩).1
    rw [(directSum_iff_rank (fun _ : Fin n => A) P).mp s] at hp
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at hp
  · intro h
    apply generates_of_simples hasFiniteSums hasSimpleDecompositions
    intro B hB
    have pos : 0 < rank B := ((simple_iff_rank_one _).mp hB).symm ▸ Nat.one_pos
    obtain ⟨f,hf⟩ := (linked_iff_rank_pos A B).mpr ⟨h,pos⟩
    let a := (rightAdjointData f).2
    let := counit_isSplitEpi k a hf
    exact ⟨⟨f, _, ⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩⟩

/-- Finite-dimensional vector spaces form a simple generator. -/
theorem vect_generates : Generates (vect k) :=
  (generates_iff_rank_pos _).mpr (by rw [rank_vect]; exact Nat.one_pos)

/-- The class of vector spaces is the only connected component of simples. -/
@[instance_reducible] def uniqueComponent : Unique (Components k (TwoVect.{u,u+1} k)) where
  default := Quotient.mk _ ⟨vect k, simple_vect⟩
  uniq x := by
    induction x using Quotient.inductionOn with
    | _ A => exact Quotient.sound (connected A.1 (vect k) A.2 simple_vect)

/-- For 2Vect, the only remaining condition in the decomposed definition
of finite semisimplicity is splitting all 2-condensation monads.
This reduction does not establish the splitting condition. -/
theorem finiteSemisimple_iff_condensationComplete :
    FiniteSemisimple k (TwoVect.{u,u+1} k) ↔ IsCondensationComplete (TwoVect.{u,u+1} k) := by
  refine ⟨fun _ => (FiniteSemisimple.complete (k := k)).2, fun h => ?_⟩
  exact { locallyFiniteSemisimple, hasAdjoints with
    complete := ⟨hasFiniteSums, h⟩
    decomposition := hasSimpleDecompositions
    finiteSimples := finiteSimpleObjects }

end Tuples
end TwoVect
end CatLib.TwoCategory
