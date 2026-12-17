/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:12:22 +08:00
-/
module

public import CatLib.TwoCategory.Components
public import CatLib.TwoCategory.SumCondensation

/-! # Generators for finite semisimple 2-categories

In the decomposed formulation of finite semisimplicity, take a sum of
representatives of the simple objects. All objects are then condensations of
finite sums of copies of this generator. In the connected case any simple
object suffices. This gives the generation step of reconstruction.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B]

/-- Each object arises from finite sums of `G` by splitting a 2-condensation.
This is the generation condition, independent of any universal property. -/
def Generates (G : B) : Prop :=
  ∀ Y : B, ∃ (n : ℕ) (P : B),
    Nonempty (DirectSum (fun _ : Fin n => G) P) ∧ Nonempty (Condensation P Y)

/-- Closure under finite sums and splittings of 2-condensation monads.
Local idempotent completeness is automatic for abelian hom categories. -/
def CauchyComplete (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] : Prop :=
  HasFiniteSums B ∧ IsCondensationComplete B

variable [∀ X Y : B, Abelian (X ⟶ Y)]

/-- Each object is a finite direct sum of objects with simple identity 1-cell. -/
def HasSimpleDecompositions (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] : Prop :=
  ∀ Y : B, ∃ (n : ℕ) (D : Fin n → B), (∀ i, SimpleObject (D i)) ∧ Nonempty (DirectSum D Y)

/-- A finite family meeting every equivalence class of simple objects. -/
def FiniteSimpleObjects (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] : Prop :=
  ∃ (n : ℕ) (D : Fin n → B), (∀ i, SimpleObject (D i)) ∧
    ∀ Y : B, SimpleObject Y → ∃ i, Nonempty (Bicategory.Equivalence (D i) Y)

/-- The decomposed version of finite semisimplicity, following Douglas–Reutter
§§1.2–1.4. The splitting condition uses nonunital 2-condensation monads. -/
class FiniteSemisimple (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyFiniteSemisimple k B, HasAdjoints B where
  complete : CauchyComplete B
  decomposition : HasSimpleDecompositions B
  finiteSimples : FiniteSimpleObjects B

/-- It suffices to condense onto the simple objects. The diagonal matrix
of those condensations then reaches an arbitrary finite sum. -/
theorem generates_of_simples (sums : HasFiniteSums B) (dec : HasSimpleDecompositions B)
    {G : B} (h : ∀ X : B, SimpleObject X → Nonempty (Condensation G X)) : Generates G := by
  intro Y
  obtain ⟨n, D, hs, ⟨q⟩⟩ := dec Y
  obtain ⟨P, ⟨p⟩⟩ := sums n (fun _ => G)
  exact ⟨n, P, ⟨p⟩, ⟨p.condensation q (fun i => (h _ (hs i)).some)⟩⟩

/-- The direct sum of a finite family of simple representatives generates. -/
theorem exists_generator_of_decomposition (sums : HasFiniteSums B)
    (dec : HasSimpleDecompositions B) (fin : FiniteSimpleObjects B) :
    ∃ G : B, Generates G := by
  obtain ⟨n, D, _, cover⟩ := fin
  obtain ⟨G, ⟨p⟩⟩ := sums n D
  refine ⟨G, generates_of_simples sums dec ?_⟩
  intro Y hY
  obtain ⟨i, ⟨e⟩⟩ := cover Y hY
  let c : Condensation G (D i) := ⟨p.π i, p.ι₀ i, Retract.ofIso (p.diagonal i).symm⟩
  exact ⟨c.comp (Condensation.ofEquivalence e)⟩

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- There is a generator with multifusion endomorphism category. -/
theorem exists_multifusion_generator [FiniteSemisimple k B] :
    ∃ G : B, Generates G ∧ Nonempty (MultifusionCategory k (EndMonoidal G)) := by
  obtain ⟨G, hG⟩ := exists_generator_of_decomposition (B := B)
    (FiniteSemisimple.complete (k := k)).1 (FiniteSemisimple.decomposition (k := k))
    (FiniteSemisimple.finiteSimples (k := k))
  exact ⟨G, hG, ⟨endMultifusion k G⟩⟩

/-- Any two simple objects are linked by a nonzero 1-cell. -/
def Connected (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] : Prop :=
  ∀ X Y : B, SimpleObject X → SimpleObject Y → Linked X Y

include k in
/-- In a connected finite semisimple 2-category the right adjoint of a
nonzero map from the chosen simple gives a condensation onto each simple. -/
theorem simple_generates [FiniteSemisimple k B] (h : Connected B) (X : B)
    [hx : SimpleObject X] : Generates X := by
  apply generates_of_simples (FiniteSemisimple.complete (k := k)).1
    (FiniteSemisimple.decomposition (k := k))
  intro Y hy
  obtain ⟨f, hf⟩ := h X Y hx hy
  let := HasAdjoints.isLeftAdjoint f
  let a := Bicategory.Adjunction.ofIsLeftAdjoint f
  let := counit_isSplitEpi k a hf
  exact ⟨⟨f, _, ⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩⟩

end CatLib.TwoCategory
