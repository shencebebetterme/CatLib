/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 10:58:52 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SplitProj
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Traces natural under precomposition

The multiplicities are computed in the source of the additive functor,
even when the target Hom spaces have different dimensions.
-/

public section
namespace CategoryTheory

/-- Two operators related by precomposing with an isomorphism have the same trace. -/
theorem Linear.trace_precomp_iso {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {A B Y : C} (e : A ≅ B)
    (T : Module.End k (A ⟶ Y)) (S : Module.End k (B ⟶ Y))
    (h : ∀ f, S (e.inv ≫ f) = e.inv ≫ T f) :
    LinearMap.trace k _ T = LinearMap.trace k _ S := by
  let E := Linear.homCongr k e (Iso.refl Y)
  have nat (f) : S (E f) = E (T f) := by
    simpa only [E, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id] using h f
  rw [← LinearMap.trace_conj' T E]
  congr 1
  ext x
  rw [LinearEquiv.conj_apply_apply, ← nat, E.apply_symm_apply]

namespace Semisimple.Decomposition

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    {I : Type*} [Fintype I] {X : I → C} {Z : C}

/-- A natural operator on Hom spaces out of an additive functor has a
multiplicity-weighted trace on each split object. -/
theorem trace_precomp_eq_sum (E : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ a : k, f = a • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (F : C ⥤ D) [F.Additive] (Y : D) [∀ A, FiniteDimensional k (F.obj A ⟶ Y)]
    (T : ∀ A, Module.End k (F.obj A ⟶ Y))
    (nat : ∀ {A B} (f : A ⟶ B) (u : F.obj B ⟶ Y), T A (F.map f ≫ u) = F.map f ≫ T B u) :
    LinearMap.trace k _ (T Z) =
      ∑ i : I, (Module.finrank k (X i ⟶ Z) : k) * LinearMap.trace k _ (T (X i)) := by
  let P {A B : C} (f : A ⟶ B) := Linear.leftComp k Y (F.map f)
  let τ (A : C) (f : A ⟶ A) := LinearMap.trace k _ ((P f).comp (T A))
  have comp {A B U : C} (f : A ⟶ B) (g : B ⟶ U) : P (f ≫ g) = (P f).comp (P g) := by
    ext u
    simp [P]
  have cyc (A B : C) (f : A ⟶ B) (g : B ⟶ A) : τ A (f ≫ g) = τ B (g ≫ f) := by
    have e : (T A).comp (P f) = (P f).comp (T B) := LinearMap.ext (nat f)
    dsimp only [τ]
    rw [comp, comp, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, e, LinearMap.comp_assoc]
  have add (A : C) (f g : A ⟶ A) : τ A (f + g) = τ A f + τ A g := by
    have e : P (f + g) = P f + P g := by ext u; simp [P, Preadditive.add_comp]
    simp only [τ, e, LinearMap.add_comp, map_add]
  have zero (A : C) : τ A 0 = 0 := by
    simpa using (add A 0 0).symm
  have one (A : C) : τ A (𝟙 A) = LinearMap.trace k _ (T A) := by
    have e : P (𝟙 A) = LinearMap.id := by ext u; simp [P]
    simp only [τ, e, LinearMap.id_comp]
  simpa only [one, nsmul_eq_mul] using E.cyclic_id_eq_sum_finrank_smul o hs h0 τ zero add cyc

end Semisimple.Decomposition
end CategoryTheory
