/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:24:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Radicals of cyclic trace pairings

The matrix test of Etingof–Ostrik, *On semisimplification of tensor categories*,
§2, Lemma 2.2, uses neither tensor products nor duals. The trace may take values
in a vector space, for example the endomorphisms of a nonsimple tensor unit.
Nilpotent vanishing follows from cyclicity and image factorizations.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
  (V : Type*) [AddCommGroup V] [Module k V]

/-- A linear trace on the category, satisfying `tr (f ≫ g) = tr (g ≫ f)`
even when `f` and `g` map between different objects. -/
structure CyclicTrace where
  tr : ∀ X : C, (X ⟶ X) →ₗ[k] V
  cyclic : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)

namespace CyclicTrace
variable {k C V} (t : CyclicTrace k C V) {X Y Z : C}

/-- The radical of the pairing `(f,g) ↦ t.tr X (f ≫ g)` on maps `X ⟶ Y`. -/
def radical (X Y : C) : Submodule k (X ⟶ Y) where
  carrier := { f | ∀ g : Y ⟶ X, t.tr X (f ≫ g) = 0 }
  add_mem' hf hg h := by rw [Preadditive.add_comp, map_add, hf, hg, add_zero]
  zero_mem' h := by simp
  smul_mem' a _ hf h := by rw [Linear.smul_comp, map_smul, hf, smul_zero]

/-- The radical is a two-sided ideal, so `a ≫ f ≫ b` vanishes in the trace quotient
whenever `f` does. -/
theorem sandwich {W : C} {f : X ⟶ Y} (hf : f ∈ t.radical X Y) (a : W ⟶ X) (b : Y ⟶ Z) :
    a ≫ f ≫ b ∈ t.radical W Z := by
  intro g
  rw [Category.assoc, t.cyclic a]
  simpa only [Category.assoc] using hf (b ≫ g ≫ a)

/-- Splitting both identities as sums of projections followed by inclusions
reduces radical membership to the entries `ι i ≫ f ≫ π j`. -/
theorem mem_radical_iff_components {I J : Type*} [Fintype I] [Fintype J]
    {A : I → C} {B : J → C}
    (u : ∀ i, A i ⟶ X) (p : ∀ i, X ⟶ A i) (hX : ∑ i, p i ≫ u i = 𝟙 X)
    (v : ∀ j, B j ⟶ Y) (q : ∀ j, Y ⟶ B j) (hY : ∑ j, q j ≫ v j = 𝟙 Y) (f : X ⟶ Y) :
    f ∈ t.radical X Y ↔ ∀ i j, u i ≫ f ≫ q j ∈ t.radical (A i) (B j) := by
  refine ⟨fun hf i j => t.sandwich hf _ _, fun h => ?_⟩
  have eq : f = ∑ i, ∑ j, p i ≫ (u i ≫ f ≫ q j) ≫ v j := by
    simp only [Category.assoc, ← Preadditive.comp_sum, hY, Category.comp_id]
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, hX, Category.id_comp]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => t.sandwich (h i j) _ _

end CyclicTrace
end CatLib

namespace CatLib.CyclicTrace
open CategoryTheory Limits

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) {X Y : C}

omit [Abelian C] in
private theorem image_pow (p : X ⟶ Y) (i : Y ⟶ X) (n : ℕ) :
    p ≫ (End.of (i ≫ p) ^ n).asHom = (End.of (p ≫ i) ^ n).asHom ≫ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', End.mul_asHom, ← Category.assoc, ih]

/-- Cyclic traces kill nilpotents. Factoring through the image changes
`p ≫ i` to `i ≫ p` and decreases the nilpotence exponent by one. -/
theorem trace_nilpotent (f : End X) (hf : IsNilpotent f) : t.tr X f.asHom = 0 := by
  obtain ⟨n, hn⟩ := hf
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at hn
    have eq : f = 0 := by simpa using congrArg (f * ·) hn
    simp [eq]
  | succ n ih =>
    let p := factorThruImage f.asHom
    let i := image.ι f.asHom
    have hp : p ≫ i = f.asHom := image.fac _
    rw [← hp, t.cyclic]
    apply ih (End.of (i ≫ p))
    apply End.ext
    rw [End.zero_asHom, ← cancel_epi p, ← cancel_mono i, image_pow, Category.assoc, hp]
    simpa only [pow_succ', End.mul_asHom, End.zero_asHom,
      comp_zero, zero_comp] using congrArg End.asHom hn

/-- On an indecomposable of finite length every noninvertible endomorphism
has trace zero, by the dichotomy `IsUnit f ∨ IsNilpotent f`. -/
theorem trace_noniso (hX : HasFiniteLength X) (dX : Indecomposable X)
    (f : X ⟶ X) (hf : ¬ IsIso f) : t.tr X f = 0 := by
  apply t.trace_nilpotent (End.of f)
  exact (hX.isUnit_or_isNilpotent dX _).resolve_left (fun h => hf ((isUnit_iff_isIso _).mp h))

variable [IsAlgClosed k]

/-- Over an algebraically closed field the trace of any endomorphism of a
finite-length indecomposable is a scalar multiple of `t.tr X (𝟙 X)`. -/
theorem trace_eq_smul_id [FiniteDimensional k (X ⟶ X)] (hX : HasFiniteLength X)
    (dX : Indecomposable X) (f : X ⟶ X) : ∃ a : k, t.tr X f = a • t.tr X (𝟙 X) := by
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (mt (IsZero.iff_id_eq_zero X).mpr dX.1)
  have : Nontrivial (End X) := (End.homEquiv (X := X)).nontrivial
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨a, ha⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of f)
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso, Algebra.algebraMap_eq_smul_one,
    End.sub_asHom, End.smul_asHom, End.one_asHom] at ha
  have h := t.trace_noniso hX dX (f - a • 𝟙 X) ha
  rw [map_sub, map_smul, sub_eq_zero] at h
  exact ⟨a, h⟩

/-- Between indecomposables, precisely the isomorphisms onto objects with
`t.tr Y (𝟙 Y) ≠ 0` survive the trace quotient. Only the target needs finite length. -/
theorem mem_radical_iff [FiniteDimensional k (Y ⟶ Y)] (dX : Indecomposable X)
    (hY : HasFiniteLength Y) (dY : Indecomposable Y) (f : X ⟶ Y) :
    f ∈ t.radical X Y ↔ t.tr Y (𝟙 Y) = 0 ∨ ¬ IsIso f := by
  constructor
  · intro hf
    by_cases iso : IsIso f
    · left
      simpa using (t.cyclic f (inv f)).symm.trans (hf (inv f))
    exact Or.inr iso
  · intro h g
    rw [t.cyclic]
    rcases h with zero | noniso
    · obtain ⟨a, ha⟩ := t.trace_eq_smul_id hY dY (g ≫ f)
      rw [ha, zero, smul_zero]
    · refine t.trace_noniso hY dY _ fun iso => noniso ?_
      have := isIso_of_retract_of_indecomposable dX dY.1 g f
      exact IsIso.of_isIso_comp_left g f

end CatLib.CyclicTrace
