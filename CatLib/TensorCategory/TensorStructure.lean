/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import CatLib.CategoryTheory.Linear.Exact

public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import CatLib.TensorCategory.Prerequisites
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Ring categories, tensor functors and subcategories -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- A multiring category has a bilinear tensor product that is exact in both arguments.
This definition (§4.2.3) applies before duals have been constructed. -/
class MultiringCategory (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] : Prop
    extends LocallyFinite k C, MonoidalLinear k C where
  /-- Tensoring by `X` on the left preserves every short exact sequence. -/
  exact_left (X : C) (S : ShortComplex C) : S.ShortExact → (S.map (tensorLeft X)).ShortExact
  /-- Tensoring by `X` on the right preserves every short exact sequence. -/
  exact_right (X : C) (S : ShortComplex C) : S.ShortExact → (S.map (tensorRight X)).ShortExact

/-- A ring category is a multiring category whose unit has precisely scalar endomorphisms. -/
class RingCategory (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] : Prop extends MultiringCategory k C where
  /-- The canonical action of `k` on the tensor unit is an algebra isomorphism. -/
  unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))

/-- Proposition 4.2.1 gives the two exactness conditions of a multiring category. -/
instance (k : Type*) [Field k] [Linear k C] [RigidCategory C] [IsMultitensorCategory k C] :
    MultiringCategory k C where
  exact_left X _ := tensorLeft_shortExact X
  exact_right X _ := tensorRight_shortExact X

/-- A tensor category in particular satisfies the conditions for a ring category. -/
instance (k : Type*) [Field k] [Linear k C] [RigidCategory C] [IsTensorCategory k C] :
    RingCategory k C where
  unit_scalars := IsTensorCategory.unit_scalars (k := k)

/-- A quasi-tensor functor (§4.2.5) has invertible tensor comparisons natural in both
arguments and an identification of units. It is faithful, exact and linear over `k`.
The associativity diagram is the further requirement in the tensor functor definition. -/
structure QuasiTensorStructure {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    (k : Type*) [Field k] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] where
  /-- Faithfulness is part of the convention for this book. -/
  faithful : F.Faithful
  /-- The action on morphisms respects the given field. -/
  linear : F.Linear k
  /-- Short exact sequences are preserved. -/
  exactSeq : ∀ (S : ShortComplex C), S.ShortExact →
    (S.map F).ShortExact
  /-- The comparison isomorphisms are natural in both source objects. -/
  tensorIso : F.prod F ⋙ tensor D ≅ tensor C ⋙ F
  /-- The functor sends the unit to the unit up to isomorphism. -/
  unitIso : 𝟙_ D ≅ F.obj (𝟙_ C)

/-- With the coherent monoidal structure on `F` fixed, EGNO's remaining conditions
are faithfulness, linearity and exactness (§4.2.5). -/
class IsTensorFunctor {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    (k : Type*) [Field k] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Monoidal] [F.Additive] :
    Prop extends F.Faithful, F.Linear k where
  /-- Images under `F` of short exact sequences remain short exact. -/
  exactSeq (S : ShortComplex C) : S.ShortExact → (S.map F).ShortExact

omit [MonoidalPreadditive C] in
/-- The exactness condition used for preadditive categories agrees with
the short-exact-sequence formulation for abelian tensor categories. -/
theorem isTensorFunctor_iff_faithfulExactLinear {D : Type*} [Category* D] [Abelian D]
    [MonoidalCategory D] (k : Type*) [Field k] [Linear k C] [Linear k D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] : IsTensorFunctor k F ↔ IsFaithfulExactLinear k F := by
  have ex : (∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) ↔
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (Functor.exact_tfae F).out 1 4
  constructor
  · intro h
    obtain ⟨hl, hc⟩ := ex.mp h.exactSeq
    exact ⟨inferInstance, h.toLinear, h.toFaithful, hl, hc⟩
  · intro h
    exact { toFaithful := h.faithful
            toLinear := h.linear
            exactSeq := ex.mpr ⟨h.preservesFiniteLimits, h.preservesFiniteColimits⟩ }

/-- The snake identity forces both pairing morphisms to be nonzero if the identity of
`X` is nonzero. This applies also when the two kinds of dual differ. -/
theorem exactPairing_maps_ne_zero (X Y : C) [ExactPairing X Y] (hX : 𝟙 X ≠ 0) :
    η_ X Y ≠ 0 ∧ ε_ X Y ≠ 0 := by
  have cancel : (λ_ X).hom ≫ (ρ_ X).inv ≠ 0 := by
    intro h
    have := congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) h
    exact hX (by simpa using this)
  constructor <;> intro h <;> apply cancel <;>
    simpa [h] using (ExactPairing.evaluation_coevaluation X Y).symm

/-- Corrected directions in 4.3.9 for nonzero `X`: a nonzero map from the simple unit
is mono, and a nonzero map to it is epi. -/
theorem coevaluation_mono_evaluation_epi (X Y : C) [ExactPairing X Y] [Simple (𝟙_ C)]
    (hX : 𝟙 X ≠ 0) : Mono (η_ X Y) ∧ Epi (ε_ X Y) := by
  obtain ⟨hη, hε⟩ := exactPairing_maps_ne_zero X Y hX
  exact ⟨mono_of_nonzero_from_simple hη, epi_of_nonzero_to_simple hε⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An object property specifies the full replete tensor subcategory it cuts out (4.11.1).
Closure under finite biproducts, subquotients, and both duals retains the ambient
abelian rigid structure. -/
structure IsTensorSubcategory [RigidCategory C] (P : ObjectProperty C) : Prop where
  /-- Contains the tensor unit. -/
  unit : P (𝟙_ C)
  /-- Closed under finite direct sums, including the zero object. -/
  sum : ∀ {n : ℕ} (V : Fin n → C), (∀ i, P (V i)) → P (⨁ V)
  /-- Closed under subobjects, quotients and their isomorphic copies. -/
  subquotient : ∀ {X Y}, IsSubquotientOf X Y → P Y → P X
  /-- Closed under products in the indicated order. -/
  tensor : ∀ {X Y}, P X → P Y → P (X ⊗ Y)
  /-- Contains both choices of dual of each object. -/
  dual : ∀ {X : C}, P X → P (ᘁX) ∧ P Xᘁ

/-- In a locally finite tensor category, the Chevalley property says that its semisimple
objects constitute a tensor subcategory (§4.12.3). -/
def HasChevalleyProperty [RigidCategory C] : Prop :=
  IsTensorSubcategory (IsFiniteSemisimple (C := C))

/-- Every multifusion category satisfies the Chevalley property, because every object
in the ambient category is already a finite biproduct of simples. -/
theorem MultifusionCategory.hasChevalleyProperty (k : Type*) [Field k] [Linear k C]
    [RigidCategory C] [IsMultifusionCategory k C] : HasChevalleyProperty (C := C) where
  unit := IsMultifusionCategory.semisimple (k := k) _
  sum _ _ := IsMultifusionCategory.semisimple (k := k) _
  subquotient _ _ := IsMultifusionCategory.semisimple (k := k) _
  tensor _ _ := IsMultifusionCategory.semisimple (k := k) _
  dual _ := ⟨IsMultifusionCategory.semisimple (k := k) _, IsMultifusionCategory.semisimple (k := k) _⟩

section Adjoint
variable [RigidCategory C]

/-- The objects in the smallest tensor Serre subcategory containing the generators `P`.
The intersection formulation avoids choosing presentations by extensions and subquotients. -/
def tensorSerreClosure (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ Q : ObjectProperty C, IsTensorSubcategory Q → Q.IsSerreClass →
    (∀ Y, P Y → Q Y) → Q X

/-- The adjoint subcategory of the subcategory on `P` is generated by `X ⊗ X*` for its
simple objects `X`. Applied to all objects this is Definition 4.14.5. -/
def adjointSubcategory (P : ObjectProperty C) : ObjectProperty C :=
  tensorSerreClosure (fun Y => ∃ X : C, P X ∧ Simple X ∧ Nonempty (Y ≅ X ⊗ Xᘁ))

/-- The upper central series of a semisimple tensor category iterates the adjoint
construction, starting with all objects. -/
def tensorUpperCentral : ℕ → ObjectProperty C
  | 0 => fun _ => True
  | n+1 => adjointSubcategory (tensorUpperCentral n)

/-- The commutator in §4.14.10 is generated by the simple `X` for which `X ⊗ X*`
belongs to `P`. The book uses it when the Grothendieck ring is commutative. -/
def commutatorSubcategory (P : ObjectProperty C) : ObjectProperty C :=
  tensorSerreClosure (fun X => Simple X ∧ P (X ⊗ Xᘁ))

/-- For a fusion category, nilpotence means that some term of the upper central series
consists of finite biproducts of the tensor unit, the embedded copy of Vec. -/
def IsNilpotentFusion (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] : Prop :=
  ∃ n, ∀ X : C, tensorUpperCentral n X ↔ ∃ m : ℕ, Nonempty (X ≅ ⨁ (fun _ : Fin m => 𝟙_ C))

end Adjoint

/-- The semisimple multitensor categories of corrected §4.10.1 may have infinitely
many simple classes. Each individual object is a finite sum of simples. -/
class SemisimpleMultitensorCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] : Prop
    extends IsMultitensorCategory k C where
  semisimple (X : C) : IsFiniteSemisimple X

instance (k : Type*) [Field k] [Linear k C] [RigidCategory C] [IsMultifusionCategory k C] :
    SemisimpleMultitensorCategory k C where
  semisimple := IsMultifusionCategory.semisimple (k := k)

/-- A categorification of a based ring of any rank (§4.10.1) identifies its basis
bijectively with the simple classes of a semisimple multitensor category. -/
structure Categorification {ι A : Type*} [Ring A] (B : BasedRingData ι A)
    (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C] where
  /-- Identification of the given ring with the object-generator presentation. -/
  ringEquiv : A ≃+* GrothendieckRing C
  /-- Label each isomorphism class of simple objects by exactly one basis index. -/
  indices : ι ≃ SimpleClass C
  /-- The ring equivalence sends each basis vector to its specified simple class. -/
  on_basis : ∀ i, ringEquiv (B.basis i) = GrothendieckRing.of (indices i).rep

end CatLib
