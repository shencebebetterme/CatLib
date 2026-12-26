/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Skeletal

/-! # Finite linear abelian categories -/

@[expose] public section

namespace CatLib

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C]

section SimpleClasses

variable [HasZeroMorphisms C]

/-- The book's set `O(C)` is the skeleton of the full subcategory of simple objects of `C`. -/
abbrev SimpleClass (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :=
  Skeleton (ObjectProperty.FullSubcategory (Simple : ObjectProperty C))

/-- The isomorphism class of the simple object `X`. -/
def SimpleClass.of (X : C) [Simple X] : SimpleClass C :=
  toSkeleton (⟨X, inferInstance⟩ : ObjectProperty.FullSubcategory (Simple : ObjectProperty C))

/-- Choose a representative in `C` of the simple isomorphism class `i`. -/
def SimpleClass.rep (i : SimpleClass C) : C :=
  ((fromSkeleton _).obj i).obj

/-- The representative selected for `i` is simple. -/
instance SimpleClass.simple_rep (i : SimpleClass C) : Simple i.rep :=
  ((fromSkeleton _).obj i).property

/-- Taking the class of the representative recovers `i`. -/
@[simp] theorem SimpleClass.of_rep (i : SimpleClass C) : .of i.rep = i :=
  toSkeleton_fromSkeleton_obj i

/-- The chosen representative of the class of `X` is isomorphic to `X`. -/
def SimpleClass.repOfIso (X : C) [Simple X] : (SimpleClass.of X).rep ≅ X :=
  (ObjectProperty.ι (Simple : ObjectProperty C)).mapIso (fromSkeletonToSkeletonIso
    (⟨X, inferInstance⟩ : ObjectProperty.FullSubcategory (Simple : ObjectProperty C)))

/-- Simple objects `X` and `Y` give the same class exactly when they are isomorphic in `C`. -/
theorem SimpleClass.of_eq_iff {X Y : C} [Simple X] [Simple Y] :
    SimpleClass.of X = .of Y ↔ Nonempty (X ≅ Y) := by
  change toSkeleton _ = toSkeleton _ ↔ _
  rw [toSkeleton_eq_toSkeleton_iff]
  exact ⟨Nonempty.map (ObjectProperty.ι (Simple : ObjectProperty C)).mapIso,
    fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk (Simple : ObjectProperty C)
      (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩) e⟩⟩

end SimpleClasses

section Series

variable [HasZeroMorphisms C]

/-- A Jordan–Hölder filtration of `X` (§1.5). Each step records the short exact
sequence from the preceding stage to the next, including the simple quotient. -/
inductive ObjectCompositionSeries : C → Type (max u v)
  /-- A zero object `X` has the empty filtration. -/
  | zero {X : C} (hX : IsZero X) : ObjectCompositionSeries X
  /-- Given a filtration of `S.X₁`, append the inclusion into `S.X₂` with quotient `S.X₃`. -/
  | snoc (S : ShortComplex C) (hS : S.ShortExact) (simple : Simple S.X₃)
      (prev : ObjectCompositionSeries S.X₁) : ObjectCompositionSeries S.X₂

/-- The multiset of simple quotients in the filtration `s`, counted with repetition. -/
def ObjectCompositionSeries.factors {X : C} (s : ObjectCompositionSeries X) :
    Multiset (SimpleClass C) :=
  match s with
  | .zero _ => 0
  | .snoc S _ h prev => @SimpleClass.of _ _ _ S.X₃ h ::ₘ prev.factors

/-- The length of the given Jordan–Hölder series `s` is its number of simple quotients. -/
def ObjectCompositionSeries.length {X : C} (s : ObjectCompositionSeries X) : ℕ :=
  s.factors.card

/-- The object `X` has finite length when it admits a Jordan–Hölder series (§1.5.3). -/
def HasFiniteLength (X : C) : Prop := Nonempty (ObjectCompositionSeries X)

/-- Zero objects admit the empty filtration. -/
theorem HasFiniteLength.zero (X : C) (h : IsZero X) : HasFiniteLength X :=
  ⟨.zero h⟩

/-- Append a simple quotient to any finite filtration. -/
theorem HasFiniteLength.snoc {S : ShortComplex C} (hX : HasFiniteLength S.X₁)
    (hS : S.ShortExact) (hZ : Simple S.X₃) : HasFiniteLength S.X₂ :=
  hX.map (.snoc S hS hZ)

end Series

section Abelian

variable [Abelian C]

/-- A monomorphism whose cokernel is simple gives one more step in a composition series. -/
theorem HasFiniteLength.step {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    (hi : Mono i) (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hX : HasFiniteLength X) (hZ : Simple Z) : HasFiniteLength Y :=
  hX.snoc (S := ShortComplex.mk i p w)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp.some)
      hi (epi_of_isColimit_cofork hp.some)) hZ

/-- Induction by a simple quotient, with the maps in the short exact sequence explicit. -/
@[elab_as_elim]
theorem HasFiniteLength.induction_on {P : C → Prop} {X : C} (hX : HasFiniteLength X)
    (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → HasFiniteLength X → Simple Z → P X → P Y) :
    P X := by
  obtain ⟨s⟩ := hX
  induction s with
  | zero h => exact zero _ h
  | snoc S h hz s ih => exact step S.f S.g S.zero h.mono_f ⟨h.gIsCokernel⟩ ⟨s⟩ hz ih

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In the finite-length setting of §4.1, a semisimple object `X` is a finite
biproduct of simples. A summand can repeat, and the empty family gives the zero object. -/
def IsFiniteSemisimple (X : C) : Prop :=
  ∃ (n : ℕ) (V : Fin n → C), (∀ i, Simple (V i)) ∧ Nonempty (X ≅ ⨁ V)

variable (k : Type w) [Field k] (C) [Linear k C]

/-- In a locally finite `k`-linear abelian category `C` (§1.8.1), each Hom space
is finite-dimensional and each object has a finite Jordan–Hölder filtration. -/
class LocallyFinite (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop where
  /-- Morphisms from `X` to `Y` form a finite-dimensional vector space over `k`. -/
  hom_finite (X Y : C) : FiniteDimensional k (X ⟶ Y)
  /-- Every object `X` in `C` has finite length. -/
  finite_length (X : C) : HasFiniteLength X

attribute [instance] LocallyFinite.hom_finite

/-- Projective presentations of the two ends of a short exact sequence `S` give a
presentation of its middle term. The source is the sum of the two projectives. -/
def presentationOfShortExact {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)
    (hS : S.ShortExact) (A : ProjectivePresentation S.X₁) (B : ProjectivePresentation S.X₃) :
    ProjectivePresentation S.X₂ := by
  have := hS.epi_g
  let lift := Projective.factorThru B.f S.g
  refine { p := A.p ⊞ B.p, f := biprod.desc (A.f ≫ S.f) lift, epi := ?_ }
  apply Preadditive.epi_of_cancel_zero
  intro Z g hg
  have h₁ : S.f ≫ g = 0 := by
    apply (cancel_epi A.f).1
    simpa using congrArg (biprod.inl ≫ ·) hg
  have h₂ : lift ≫ g = 0 := by simpa using congrArg (biprod.inr ≫ ·) hg
  obtain ⟨q, hq⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel g h₁
  change S.g ≫ q = g at hq
  have hq₀ : q = 0 := by
    apply (cancel_epi B.f).1
    rw [← Projective.factorThru_comp B.f S.g, Category.assoc, hq]
    simpa [lift] using h₂
  simp [← hq, hq₀]

/-- The simple covers in §1.8.6 give enough projectives in Mathlib's sense.
Induction on a composition series builds an epimorphism onto every object. -/
theorem presentationOfSimpleCovers {C : Type u} [Category.{v} C] [Abelian C]
    (covers : ∀ (X : C) [Simple X], ∃ (P : C) (p : P ⟶ X), IsProjectiveCover p)
    {X : C} (finite : HasFiniteLength X) : Nonempty (ProjectivePresentation X) := by
    obtain ⟨s⟩ := finite
    induction s with
    | zero hx => exact ⟨{ p := _, projective := hx.projective, f := 𝟙 _ }⟩
    | snoc S hs simple prev ih =>
      obtain ⟨P, p, hp⟩ := covers S.X₃
      exact ih.map fun A ↦ presentationOfShortExact S hs A { p := P, f := p, projective := hp.projective, epi := hp.epi }

/-- The intrinsic definition (§1.8.6) adds a projective cover of each simple
object and finitely many isomorphism classes of simples to local finiteness over `k`. -/
class FiniteAbelianCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop extends LocallyFinite k C, EnoughProjectives C where
  /-- Each simple `X` admits an epimorphism from a projective object, minimal among such epis. -/
  exists_cover (X : C) [Simple X] : ∃ (P : C) (p : P ⟶ X), IsProjectiveCover p
  /-- There are finitely many simple objects up to isomorphism. -/
  finite_simples : Finite (SimpleClass C)

  presentation X := presentationOfSimpleCovers exists_cover (finite_length X)

/-- In a split `k`-linear category, every simple object has endomorphism algebra `k` (§4.16). -/
def IsSplit (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop :=
  ∀ (X : C) [Simple X], Function.Bijective (algebraMap k (End X))

/-- Over an algebraically closed field `k`, a locally finite category `C` is split (§1.8.4).
Schur's lemma identifies each endomorphism with a scalar multiple of the identity. -/
theorem split_of_isAlgClosed [IsAlgClosed k] [LocallyFinite k C] : IsSplit k C := by
  intro X _
  refine ⟨(algebraMap k (End X)).injective, ?_⟩
  intro f
  obtain ⟨r, h⟩ := endomorphism_simple_eq_smul_id k f.asHom
  exact ⟨r, End.ext (by simpa [Algebra.algebraMap_eq_smul_one] using h)⟩

end Abelian


end

end CatLib
