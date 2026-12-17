/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:20:51 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleCoefficients
public import CatLib.HopfAlgebra.PointedCoradical
public import Mathlib.Algebra.Category.ModuleCat.Simple

/-! # Composition length and the coradical filtration

Every composition step is annihilated by the Jacobson radical of the
dual algebra, so the coefficients of a length `n + 1` comodule belong
to the nth coradical stage. For a pointed coalgebra, length is dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits finiteRational
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

namespace finiteRational
variable {A : Type w} [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)
local notation "P" => finiteRational e

/-- A simple rational module is simple over the whole dual algebra. -/
theorem isSimpleModule_of_simple (X : (P).FullSubcategory) [Simple X] :
    IsSimpleModule A X.obj := by
  apply (simple_iff_isSimpleModule' X.obj).mp
  constructor
  intro Y f _
  let Y' : (P).FullSubcategory := ⟨Y, (P).prop_of_mono f X.property⟩
  let f' : Y' ⟶ X := (P).homMk f
  let : (P).ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  let : Mono f' := (P).ι.mono_of_mono_map (show Mono ((P).ι.map f') from inferInstanceAs (Mono f))
  change IsIso ((P).ι.map f') ↔ (P).ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' (P).ι, ne_eq, (P).ι.map_eq_zero_iff,
    Simple.mono_isIso_iff_nonzero]

/-- The power of the Jacobson radical indexed by a composition series
annihilates the entire module. -/
theorem jacobson_pow_annihilates {X : (P).FullSubcategory} (s : ObjectCompositionSeries X) :
    ∀ a ∈ (Ring.jacobson A ^ s.length : Ideal A), ∀ x : X.obj, a • x = 0 := by
  induction s with
  | @zero X h =>
    have : Subsingleton X.obj := ModuleCat.isZero_iff_subsingleton.mp ((P).ι.map_isZero h)
    exact fun _ _ _ => Subsingleton.elim _ _
  | snoc S he hs prev ih =>
    have := isSimpleModule_of_simple e S.X₃
    have ex := he.map_of_exact (P).ι
    have hx := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex.exact
    intro a ha x
    have len : (ObjectCompositionSeries.snoc S he hs prev).length = prev.length + 1 :=
      Multiset.card_cons _ _
    rw [len, Submodule.pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      have hc' : S.g.hom.hom (c • x) = 0 := by
        rw [map_smul]
        exact Module.mem_annihilator.mp
          (IsSemisimpleModule.jacobson_le_annihilator A S.X₃.obj hc) _
      obtain ⟨y, hy⟩ := (hx (c • x)).mp hc'
      change S.f.hom.hom y = c • x at hy
      rw [mul_smul, ← hy, ← map_smul, ih b hb y, map_zero]
    · intro b c hb hc
      rw [add_smul, hb, hc, add_zero]

end finiteRational

namespace FiniteRightComodule
variable [Coalgebra k C]
local notation "E" => WithConv.linearEquiv k (C →ₗ[k] k)

/-- Length bounds the coradical filtration of every coefficient, over
any coalgebra and in every characteristic. -/
theorem coefficientSpace_le_coradical {X : FiniteRightComodule k C}
    (s : ObjectCompositionSeries X) {n : ℕ} (hs : s.length = n + 1) :
    coefficientSpace E X ≤ coalgebraCoradicalFiltration k C n := by
  intro x hx
  apply (mem_coalgebraCoradicalFiltration k C n x).mpr
  intro a ha
  rw [← hs] at ha
  exact (annihilates_iff E X a).mp (jacobson_pow_annihilates E s a ha) hx

/-- Every composition factor of a finite comodule over a pointed coalgebra
has dimension one. Thus every composition series has length equal to dimension. -/
theorem length_eq_finrank (hp : IsPointedCoalgebra k C) {X : FiniteRightComodule k C}
    (s : ObjectCompositionSeries X) : s.length = Module.finrank k X.obj := by
  induction s with
  | @zero X h =>
    have : Subsingleton X.obj :=
      ModuleCat.isZero_iff_subsingleton.mp ((finiteRational E).ι.map_isZero h)
    rw [Module.finrank_zero_of_subsingleton]
    rfl
  | snoc S he hs prev ih =>
    have := isSimpleModule_of_simple E S.X₃
    rw [finrank_shortExact E S he, hp.finrank_simple S.X₃, ← ih]
    exact Multiset.card_cons _ _

theorem exists_length_iff_finrank (hp : IsPointedCoalgebra k C)
    (X : FiniteRightComodule k C) (n : ℕ) :
    (∃ s : ObjectCompositionSeries X, s.length = n) ↔ Module.finrank k X.obj = n := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  exact ⟨fun ⟨t, ht⟩ => (length_eq_finrank hp t).symm.trans ht,
    fun h => ⟨s, (length_eq_finrank hp s).trans h⟩⟩

end FiniteRightComodule
end CatLib
