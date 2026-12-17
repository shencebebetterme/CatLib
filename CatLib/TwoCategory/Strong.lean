/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:26:07 +08:00
-/
module

public import CatLib.TwoCategory.Fusion
public import CatLib.FusionCategory.Trivialization
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Monoidal.LinearDescent
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Bosonic strongly fusion 2-categories

The simple loops on the tensor unit are all isomorphic to the identity.
Over an algebraically closed field this condition gives the braided tensor
equivalence with vector spaces by applying `Hom(𝟙,−)` to the loops.
The converse uses only the underlying equivalence of categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitHom
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
universe v u t

set_option backward.isDefEq.respectTransparency false in
/-- A finite linear braided category with simple unit in which every
object is a finite sum of units is braided equivalent to vector spaces.
The field and the morphisms may live in different universes. -/
def equivalenceSmall (k : Type t) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [Simple (𝟙_ C)]
    (units : ∀ X : C, IsSumOfTensorUnits X) :
    LinearBraidedEquivalence k C (FGModuleCat.{t} k) := by
  letI : LocallySmall.{t} C := ⟨fun X Y =>
    ⟨_, ⟨(Module.finBasis k (X ⟶ Y)).equivFun.toEquiv⟩⟩⟩
  let E := ShrinkHoms.equivalence.{t} C
  let e := Monoidal.equivalenceTransported E
  let D := Monoidal.Transported E
  letI := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  letI := e.fullyFaithfulInverse.additive_ofFullyFaithful
  letI := linearOfFullyFaithful k e.inverse e.fullyFaithfulInverse
  letI := linearFunctor_ofFullyFaithful k e.inverse e.fullyFaithfulInverse
  letI : e.symm.functor.Additive := ‹e.inverse.Additive›
  letI : e.functor.Additive := e.symm.inverse_additive
  letI : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  letI : e.functor.Linear k := Equivalence.inverseLinear (R := k) e.symm
  letI := monoidalPreadditiveOfEpiTensorators e.inverse
  letI := monoidalLinearOfEpiTensorators e.inverse k
  letI : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  letI : Abelian D := abelianOfEquivalence e.inverse
  letI := FiniteAbelianCategory.ofLinearEquivalence k e.symm
  letI := simple_obj e.functor (𝟙_ C)
  letI : Simple (𝟙_ D) := Simple.of_iso (Functor.Monoidal.εIso e.functor)
  have sc := split_of_isAlgClosed D k (𝟙_ D)
  have sums (X : D) : IsSumOfTensorUnits X :=
    (isSumOfTensorUnits_map_iff e.inverse e.fullyFaithfulInverse X).mp
      (units (e.inverse.obj X))
  let H := UnitHom.functor (C := D) k
  letI : H.IsEquivalence := UnitHom.isEquivalence k sc sums
  let L : LinearBraidedEquivalence k C D := { equiv := e }
  exact L.trans {
    equiv := H.asEquivalence
    braided := UnitHom.braided k sc sums
    additive := inferInstanceAs H.Additive
    linear := inferInstanceAs (H.Linear k) }

end CatLib.UnitHom

namespace CatLib.TwoCategory.Gray
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
universe w v u t

section Strong
variable {B : Type u} [Bicategory.{w,v} B] [Bicategory.Strict B]
  (k : Type t) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The bosonic case of strong fusion. The identity of the tensor unit
is the only simple loop up to isomorphism. -/
structure IsStronglyFusion (G : MonoidStructure B) : Prop extends IsFusion k G where
  simpleLoop (S : EndMonoidal G.unit) [Simple S] : Nonempty (S ≅ 𝟙 G.unit)

variable {k} {G : MonoidStructure B}

/-- A strongly fusion 2-category has a rank-one category of loops. -/
theorem IsStronglyFusion.omega_unique (h : IsStronglyFusion k G) :
    Subsingleton (SimpleClass (EndMonoidal G.unit)) := by
  constructor
  intro i j
  have e : Nonempty (i.rep ≅ j.rep) :=
    ⟨(h.simpleLoop i.rep).some ≪≫ (h.simpleLoop j.rep).some.symm⟩
  simpa using SimpleClass.of_eq_iff.mpr e

/-- The rank-one condition suffices once the unit is known to be simple. -/
theorem IsFusion.stronglyFusion_iff_subsingleton (h : IsFusion k G) :
    IsStronglyFusion k G ↔ Subsingleton (SimpleClass (EndMonoidal G.unit)) := by
  refine ⟨IsStronglyFusion.omega_unique, fun s => ⟨h, ?_⟩⟩
  let := h.simple
  intro S _
  exact SimpleClass.of_eq_iff.mp (s.elim (SimpleClass.of S) (SimpleClass.of (𝟙 G.unit)))

/-- A numerical form of the unique-simple criterion. -/
theorem IsFusion.stronglyFusion_iff_rank_one (h : IsFusion k G) :
    IsStronglyFusion k G ↔ Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 := by
  let := h.simple
  rw [h.stronglyFusion_iff_subsingleton, Nat.card_eq_one_iff_unique]
  exact ⟨fun s => ⟨s, ⟨SimpleClass.of (𝟙 G.unit)⟩⟩, And.left⟩

/-- Every loop is a finite biproduct of identity loops. -/
theorem IsStronglyFusion.omega_sumOfUnits (h : IsStronglyFusion k G)
    (F : EndMonoidal G.unit) : IsSumOfTensorUnits F := by
  let := h.finite
  obtain ⟨n,V,s,⟨e⟩⟩ := LocallyFiniteSemisimple.semisimple (k := k) F
  let (i : Fin n) : Simple (V i) := s i
  exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun i => (h.simpleLoop (V i)).some)⟩⟩

/-- The Eckmann–Hilton crossings satisfy the symmetry relation already
over the original field. Tensor units centralize every object, and
centralization is closed under biproducts and isomorphisms. -/
theorem IsStronglyFusion.crossing_symmetry (h : IsStronglyFusion k G)
    (F H : EndMonoidal G.unit) :
    (G.unitTensor.crossing F H).hom ≫ (G.unitTensor.crossing H F).hom = 𝟙 (F ≫ H) := by
  let := G.braided
  let := h.finite
  obtain ⟨n, ⟨e⟩⟩ := h.omega_sumOfUnits H
  exact (Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ (EndMonoidal G.unit))
    (fun _ => (Centralizes.unit_left F).symm)).of_mono_right e.hom

/-- The induced symmetry retains the braiding obtained from interchange. -/
@[instance_reducible] def IsStronglyFusion.omegaSymmetric (h : IsStronglyFusion k G) :
    SymmetricCategory (EndMonoidal G.unit) where
  toBraidedCategory := G.braided
  symmetry := h.crossing_symmetry

/-- Already an equivalence of plain categories with vector spaces forces
the unique-simple condition. -/
theorem IsFusion.stronglyFusion_of_omega_equivalence (h : IsFusion k G)
    (e : EndMonoidal G.unit ≌ FGModuleCat.{t} k) : IsStronglyFusion k G := by
  apply h.stronglyFusion_iff_subsingleton.mpr
  constructor
  intro i j
  apply (SimpleClass.equivOfEquivalence e).injective
  exact (FiniteVectorSpaces.simpleClass_eq_line k _).trans
    (FiniteVectorSpaces.simpleClass_eq_line k _).symm

end Strong

section Equivalence
variable {B : Type u} [Bicategory.{w,v} B] [Bicategory.Strict B]
  {k : Type w} [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

/-- The linear braided equivalence takes a loop `F` to the vector space of
2-cells from the identity loop to `F`. Its tensorator uses horizontal
composition, carrying the Eckmann–Hilton crossing to the ordinary flip. -/
def IsStronglyFusion.omegaEquivalence (h : IsStronglyFusion k G) :
    letI := G.braided
    LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{w} k) := by
  letI := G.braided
  letI := h.finite
  letI := h.simple
  letI := LocallyFiniteSemisimple.finite (k := k) G.unit G.unit
  let C := EndMonoidal G.unit
  have sc := split_of_isAlgClosed C k (𝟙_ C)
  let H := UnitHom.functor (C := C) k
  letI : H.IsEquivalence := UnitHom.isEquivalence k sc h.omega_sumOfUnits
  exact {
    equiv := H.asEquivalence
    braided := UnitHom.braided k sc h.omega_sumOfUnits
    additive := inferInstanceAs H.Additive
    linear := inferInstanceAs (H.Linear k) }

end Equivalence

section ArbitraryUniverses
variable {B : Type u} [Bicategory.{w,v} B] [Bicategory.Strict B]
  {k : Type t} [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

set_option backward.isDefEq.respectTransparency false in
/-- The same construction when 2-cells live in a larger universe than
the field. Finite-dimensionality allows us to shrink just the hom spaces,
transporting the original tensor product and braiding across that change. -/
def IsStronglyFusion.omegaEquivalenceSmall (h : IsStronglyFusion k G) :
    letI := G.braided
    LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{t} k) := by
  letI := G.braided
  letI := h.finite
  letI := h.simple
  letI := LocallyFiniteSemisimple.finite (k := k) G.unit G.unit
  exact UnitHom.equivalenceSmall k h.omega_sumOfUnits

/-- Bosonic strong fusion is equivalent to a braided identification of
the loop category with finite-dimensional vector spaces. -/
theorem IsFusion.stronglyFusion_iff_omega_vec (h : IsFusion k G) :
    letI := G.braided
    IsStronglyFusion k G ↔
      Nonempty (LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{t} k)) := by
  let := G.braided
  exact ⟨fun p => ⟨p.omegaEquivalenceSmall⟩,
    fun ⟨e⟩ => h.stronglyFusion_of_omega_equivalence e.equiv⟩

end ArbitraryUniverses
end CatLib.TwoCategory.Gray
