/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.Pi
public import CatLib.CategoryTheory.Abelian.Product
public import CatLib.CategoryTheory.Semisimple.RegularGenerators

/-! # Products of finite semisimple linear categories

Generalized inverses are computed componentwise. The generators are built from
the same simple skeleton used to count 1-morphisms in a finite semisimple 2-category.
-/

@[expose] public section
namespace CategoryTheory.Linear.IsFiniteSemisimple
open CategoryTheory Limits CatLib
open scoped PiAbelian CatLib.AbelianProduct ZeroObject
variable {k : Type*} [Field k]

/-- The product of two finite semisimple categories, with componentwise linear structure. -/
theorem prod {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (hC : IsFiniteSemisimple k C) (hD : IsFiniteSemisimple k D) :
    IsFiniteSemisimple k (C × D) := by
  have := hC.toIsSemisimpleCategory
  have := hD.toIsSemisimpleCategory
  have := hC.admitsFiniteAbelian
  have := hD.admitsFiniteAbelian
  let := AdmitsLocallyFinite.toAbelian k C
  let := AdmitsLocallyFinite.toAbelian k D
  have := hC.finite_simpleClasses
  have := hD.finite_simpleClasses
  have hreg {X Y : C × D} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    obtain ⟨g, hg⟩ := hC.exists_regular f.1
    obtain ⟨p, hp⟩ := hD.exists_regular f.2
    exact ⟨(g,p), Prod.ext hg hp⟩
  have hfin (X Y : C × D) : Module.Finite k (X ⟶ Y) :=
    have := hC.finiteDimensional_hom X.1 Y.1
    have := hD.finiteDimensional_hom X.2 Y.2
    inferInstanceAs (Module.Finite k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  have : HasFiniteBiproducts (C × D) := Abelian.hasFiniteBiproducts
  refine isFiniteSemisimpleCategory_of_regular k hreg hfin
    (Sum.elim (fun i : SimpleClass C => (i.rep, (0 : D))) fun j : SimpleClass D =>
      ((0 : C), j.rep)) fun X hX => ?_
  by_cases h : 𝟙 X.1 = 0
  · obtain ⟨j, f, hf⟩ := SimpleClass.exists_hom_ne_zero
      (show 𝟙 X.2 ≠ 0 from fun h' => hX (Prod.ext h h'))
    exact ⟨.inr j, (0, f), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.2) h0)⟩
  · obtain ⟨i, f, hf⟩ := SimpleClass.exists_hom_ne_zero h
    exact ⟨.inl i, (f, 0), fun h0 => hf (congrArg (fun t : _ ⟶ X => t.1) h0)⟩

/-- Finite products, including the empty family. -/
theorem pi {ι : Type*} [Finite ι] {C : ι → Type*} [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] (h : ∀ i, IsFiniteSemisimple k (C i)) :
    IsFiniteSemisimple k (∀ i, C i) := by
  have (i : ι) := (h i).toIsSemisimpleCategory
  have (i : ι) := (h i).finite_simpleClasses
  have hfin (F G : ∀ i, C i) : Module.Finite k (F ⟶ G) := by
    have (i : ι) := (h i).finiteDimensional_hom (F i) (G i)
    exact inferInstanceAs (Module.Finite k (∀ i, F i ⟶ G i))
  have : HasFiniteBiproducts (∀ i, C i) := HasFiniteBiproducts.of_hasFiniteProducts
  have : IsIdempotentComplete (∀ i, C i) := ⟨fun F p hp => by
    choose Z a b h₁ h₂ using fun i =>
      IsIdempotentComplete.idempotents_split (F i) (p i) (congrFun hp i)
    exact ⟨Z, a, b, funext h₁, funext h₂⟩⟩
  have hreg {F G : ∀ i, C i} (θ : F ⟶ G) : ∃ η : G ⟶ F, θ ≫ η ≫ θ = θ := by
    choose η hη using fun i => (h i).exists_regular (θ i)
    exact ⟨η, funext hη⟩
  let g (i : ι) (t : Option (SimpleClass (C i))) : C i := t.elim 0 (·.rep)
  refine isFiniteSemisimpleCategory_of_regular k hreg hfin
    (fun j : ∀ i, Option (SimpleClass (C i)) => fun i => g i (j i)) fun F hF => ?_
  have hi (i : ι) : ∃ (t : Option (SimpleClass (C i))) (θ : g i t ⟶ F i), θ = 0 → 𝟙 (F i) = 0 := by
    by_cases h₀ : 𝟙 (F i) = 0
    · exact ⟨none, 0, fun _ => h₀⟩
    obtain ⟨j, f, hf⟩ := SimpleClass.exists_hom_ne_zero h₀
    exact ⟨some j, f, fun hf' => (hf hf').elim⟩
  choose j θ hθ using hi
  exact ⟨j, θ, fun h₀ => hF (funext fun i => hθ i (congrFun h₀ i))⟩

end CategoryTheory.Linear.IsFiniteSemisimple
