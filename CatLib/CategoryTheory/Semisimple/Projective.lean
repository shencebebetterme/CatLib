/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Semisimple.Coproducts
public import CatLib.CategoryTheory.Semisimple.SimpleQuotients
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Projectives and split exact sequences in semisimple categories

Sections of simple quotients lift along pullbacks. Taking coproducts
makes every object projective, so every additive functor to another
abelian category preserves short exact sequences. No finiteness
hypothesis on the set of simple classes is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
universe w v u

variable {C : Type u} [Category.{v} C]

/-- A coproduct of a family of projective objects is projective. -/
theorem _root_.CategoryTheory.Projective.of_isColimit {ι : Type w} {S : ι → C} {c : Cofan S} (hc : IsColimit c)
    (hS : ∀ i, Projective (S i)) : Projective c.pt where
  factors {E Y} f e _ := by
    have hfac : ∀ i, ∃ g : S i ⟶ E, g ≫ e = c.inj i ≫ f := fun i =>
      ⟨@Projective.factorThru _ _ _ _ _ (hS i) (c.inj i ≫ f) e _,
        @Projective.factorThru_comp _ _ _ _ _ (hS i) (c.inj i ≫ f) e _⟩
    choose g hg using hfac
    refine ⟨Cofan.IsColimit.desc hc g, Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
    rw [← Category.assoc, Cofan.IsColimit.fac, hg i]

variable [Abelian C]

/-- If all objects are finite sums of simples, each simple object `X` is projective.
Pulling an epimorphism back to `X` gives an epimorphism onto `X`. A nonzero simple
summand of the pullback provides a section and hence the desired lift. -/
theorem projective_simple_of_semisimple (semisimple : ∀ Y : C, IsFiniteSemisimple Y)
    (X : C) [Simple X] : Projective X where
  factors {E Y} f p _ := by
    have := (semisimple (pullback p f)).isSplitEpi (pullback.snd p f)
    refine ⟨section_ (pullback.snd p f) ≫ pullback.fst p f, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, IsSplitEpi.id, Category.id_comp]

/-- Objects in a semisimple abelian category are projective. -/
theorem projective_of_semisimple (hs : ∀ X : C, IsFiniteSemisimple X) (P : C) : Projective P := by
  obtain ⟨ι, _, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ :=
    HasSimpleBiproduct.exists_cofan.{0} ((hasSimpleBiproduct_iff P).mpr (hs P))
  refine Projective.of_iso e.symm (Projective.of_isColimit hc fun i => ?_)
  have := hS i
  exact projective_simple_of_semisimple hs _

/-- If all objects of an abelian category are projective, every additive functor
to an abelian category is exact, since it preserves splittings of short exact sequences. -/
theorem exact_of_all_projective {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    [∀ X : C, Projective X] (F : C ⥤ A) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ((F.exact_tfae).out 1 4).mp fun (S : ShortComplex C) (s : S.ShortExact) =>
    (s.splittingOfProjective.map F).shortExact

/-- An additive functor on a semisimple abelian category preserves all finite limits
and colimits. No finiteness assumption on the set of simple classes is needed. -/
theorem Semisimple.exact_of_semisimple {C A : Type*} [Category* C] [Abelian C] [Category* A] [Abelian A]
    (ss : ∀ X : C, IsFiniteSemisimple X) (F : C ⥤ A) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let (X : C) : Projective X := projective_of_semisimple ss X
  exact exact_of_all_projective F

namespace HasSimpleBiproducts
variable [HasSimpleBiproducts C]

theorem semisimple (X : C) : IsFiniteSemisimple X :=
  (hasSimpleBiproduct_iff X).mp (decompose X)

theorem projective (X : C) : Projective X :=
  projective_of_semisimple semisimple X

/-- Epimorphisms in a semisimple abelian category split. -/
theorem isSplitEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsSplitEpi f := by
  have := projective Y
  exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp _ _⟩

/-- Every short exact sequence has a splitting. -/
theorem nonempty_splitting_of_shortExact (S : ShortComplex C)
    (hS : S.ShortExact) : Nonempty S.Splitting :=
  have := projective S.X₃
  ⟨hS.splittingOfProjective⟩

/-- In a semisimple abelian category the middle term of a short exact sequence is isomorphic
to the direct sum of its two ends. -/
theorem nonempty_iso_biprod_of_shortExact (S : ShortComplex C)
    (hS : S.ShortExact) : Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) := by
  obtain ⟨h⟩ := nonempty_splitting_of_shortExact S hS
  exact ⟨h.isoBinaryBiproduct⟩

/-- In a semisimple abelian category, a function on objects that is invariant under
isomorphism and additive on binary direct sums is additive on short exact sequences. -/
theorem map_shortExact_of_map_biprod {M : Type*} [Add M] (φ : C → M)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y) (hadd : ∀ X Y : C, φ (X ⊞ Y) = φ X + φ Y)
    (S : ShortComplex C) (hS : S.ShortExact) : φ S.X₂ = φ S.X₁ + φ S.X₃ := by
  rw [hiso _ _ (nonempty_iso_biprod_of_shortExact S hS), hadd]

/-- Additive functors preserve finite limits and colimits. -/
theorem exact {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  Semisimple.exact_of_semisimple semisimple F

end HasSimpleBiproducts
end CatLib
