/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.TensorCategory.Pivotal.Basic

/-! # Recognition via the positive A₃ generators

The generator columns determine all simple labels. A tensor functor
matching the three generators preserves those labels, and a linear
additive one is an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification

open CategoryTheory MonoidalCategory Actions
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

universe u
variable {C D : Type u} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- Tensor the marked objects in order, starting at the unit. -/
def generatorWord (x : Color → SimpleClass D) (w : List Color) : D :=
  w.foldl (fun Y c => Y ⊗ (x c).rep) (𝟙_ D)

/-- The marked simple generators in a pseudo-unitary target. The dimension
and self-duality give the Fibonacci splitting. The two adjacent pairs have
braid length exactly three. Every simple is represented by a word. -/
structure PositiveA3 (D : Type u) [Category.{0} D] [FusionCategory ℂ D] where
  positive : IsPseudoUnitary D
  x : Color → SimpleClass D
  distinct : Function.Injective x
  dimension : ∀ c, fusionFPDim ℂ (x c).rep = φ
  dual : ∀ c, ((x c).rep)ᘁ ≅ (x c).rep
  ends : Nonempty ((x s₁).rep ⊗ (x s₃).rep ≅ (x s₃).rep ⊗ (x s₁).rep)
  adjacent : ∀ c d : Color, c.val + 1 = d.val →
    ¬ Nonempty ((x c).rep ⊗ (x d).rep ≅ (x d).rep ⊗ (x c).rep)
  braid : ∀ c d : Color, c.val + 1 = d.val →
    Nonempty (((x c).rep ⊗ (x d).rep) ⊗ (x c).rep ≅ ((x d).rep ⊗ (x c).rep) ⊗ (x d).rep)
  generates : ∀ i : SimpleClass D, ∃ w, Nonempty (generatorWord x w ≅ i.rep)

namespace HeckeRules
variable (H : HeckeRules C)

abbrev gen (c : Color) := H.e (generator c)

/-- A row with a single entry of one gives a simple tensor product. -/
theorem step (i : Fin 24) (c : Color) (v : Fin 24)
    (rule : ∀ j, rank24.N c i j = if j = v then 1 else 0) :
    Nonempty ((H.e i).rep ⊗ (H.gen c).rep ≅ (H.e v).rep) := by
  let := SimpleClass.fintype ℂ C
  apply iso_of_simple_multiplicities ℂ
  intro j
  obtain ⟨l,rfl⟩ := H.e.surjective j
  rw [H.e.injective.eq_iff]
  refine (H.fusion i c l).trans ?_
  by_cases eq : l = v <;> simp [rule,eq]

private theorem generates (v : Fin 24) :
    ∃ w, Nonempty (generatorWord H.gen w ≅ (H.e v).rep) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases eq : v = 0
    · subst v
      rw [H.unit]
      exact ⟨[], ⟨(fusionUnitClassRepIso ℂ).symm⟩⟩
    obtain ⟨i,lt,c,_,r⟩ := Actions.predecessor v eq
    obtain ⟨w, ⟨a⟩⟩ := ih i lt
    refine ⟨w ++ [c], ?_⟩
    unfold generatorWord
    rw [List.foldl_append]
    exact ⟨a ▷ᵢ (H.gen c).rep ≪≫ (H.step i c v r).some⟩

def pair (c d : Color) := rank24.mate d (generator c)

theorem pair_iso (c d : Color) (ne : c ≠ d) :
    Nonempty ((H.gen c).rep ⊗ (H.gen d).rep ≅ (H.e (pair c d)).rep) :=
  H.step (generator c) d (pair c d) ((show ∀ a b : Color, a ≠ b → ∀ j,
    rank24.N b (generator a) j = if j = pair a b then 1 else 0 by decide +kernel) c d ne)

theorem adjacent (c d : Color) (h : c.val + 1 = d.val) :
    ¬ Nonempty ((H.gen c).rep ⊗ (H.gen d).rep ≅ (H.gen d).rep ⊗ (H.gen c).rep) := by
  rintro ⟨q⟩
  have ne : c ≠ d := by intro e; subst d; omega
  let p := (H.pair_iso c d ne).some.symm ≪≫ q ≪≫ (H.pair_iso d c ne.symm).some
  have e : H.e (pair c d) = H.e (pair d c) := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨p⟩
  exact (show ∀ a b : Color, a.val + 1 = b.val → pair a b ≠ pair b a by decide +kernel)
    c d h (H.e.injective e)

theorem braid (c d : Color) (h : c.val + 1 = d.val) :
    Nonempty (((H.gen c).rep ⊗ (H.gen d).rep) ⊗ (H.gen c).rep ≅
      ((H.gen d).rep ⊗ (H.gen c).rep) ⊗ (H.gen d).rep) := by
  have ne : c ≠ d := by intro e; subst d; omega
  let v := if c = s₁ then (9 : Fin 24) else 13
  have cert : ∀ a b : Color, a.val + 1 = b.val →
      (∀ j, rank24.N a (pair a b) j = if j = (if a = s₁ then 9 else 13) then 1 else 0) ∧
      (∀ j, rank24.N b (pair b a) j = if j = (if a = s₁ then 9 else 13) then 1 else 0) :=
    by decide +kernel
  obtain ⟨l,r⟩ := cert c d h
  exact ⟨(H.pair_iso c d ne).some ▷ᵢ (H.gen c).rep ≪≫ (H.step (pair c d) c v l).some ≪≫
    (H.step (pair d c) d v r).some.symm ≪≫ (H.pair_iso d c ne.symm).some.symm ▷ᵢ (H.gen d).rep⟩

/-- The multiplication rule on the three marked columns suffices to
recognize the positive A₃ generating datum. -/
def positiveA3 (pu : IsPseudoUnitary C) : PositiveA3 C where
  positive := pu
  x := H.gen
  distinct := by
    intro c d eq
    exact (show ∀ a b, generator a = generator b → a = b by decide +kernel)
      c d (H.e.injective eq)
  dimension c := by
    rw [gen, hecke_dimensions ℂ H.e H.unit H.fusion,
      (show ∀ a, (word (generator a)).length = 1 by decide +kernel) c, pow_one]
  dual := H.sd
  ends := by
    obtain ⟨a⟩ := H.pair_iso s₁ s₃ (by decide)
    obtain ⟨b⟩ := H.pair_iso s₃ s₁ (by decide)
    rw [show pair s₃ s₁ = pair s₁ s₃ by decide +kernel] at b
    exact ⟨a ≪≫ b.symm⟩
  adjacent := H.adjacent
  braid := H.braid
  generates i := by
    obtain ⟨v,rfl⟩ := H.e.surjective i
    exact H.generates v

/-- Every strong monoidal functor on the marked generators must preserve
all simple labels. This step requires no assumption on the pivotal data. -/
theorem preserves_labels (K : HeckeRules D) (F : C ⥤ D) [F.Monoidal]
    (images : ∀ c, Nonempty (F.obj (H.gen c).rep ≅ (K.gen c).rep)) (v : Fin 24) :
    Nonempty (F.obj (H.e v).rep ≅ (K.e v).rep) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases eq : v = 0
    · subst v
      rw [H.unit, K.unit]
      exact ⟨F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫
        (fusionUnitClassRepIso ℂ).symm⟩
    obtain ⟨i,lt,c,_,r⟩ := Actions.predecessor v eq
    exact ⟨F.mapIso (H.step i c v r).some.symm ≪≫ (Functor.Monoidal.μIso F (H.e i).rep (H.gen c).rep).symm ≪≫
      ((ih i lt).some ⊗ᵢ (images c).some) ≪≫ (K.step i c v r).some⟩

/-- An additive linear tensor functor matching the generators is an
equivalence. The simple-class map is the bijection supplied by the labels. -/
theorem equivalence_of_images (K : HeckeRules D) (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear ℂ]
    (images : ∀ c, Nonempty (F.obj (H.gen c).rep ≅ (K.gen c).rep)) : F.IsEquivalence := by
  let p := H.e.symm.trans K.e
  have obj (i : SimpleClass C) : Nonempty (F.obj i.rep ≅ (p i).rep) := by
    obtain ⟨v,rfl⟩ := H.e.surjective i
    rw [show p (H.e v) = K.e v from by simp [p]]
    exact H.preserves_labels K F images v
  exact SimpleClass.isEquivalence_of_simpleEquiv F p (fun i => (obj i).some)
    (split_of_isAlgClosed D ℂ) (IsMultifusionCategory.semisimple (k := ℂ))
    (IsMultifusionCategory.semisimple (k := ℂ))

end HeckeRules
end CatLib.MoritaClassification
