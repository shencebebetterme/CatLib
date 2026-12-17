/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:39:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors

/-! # Bounding Hom dimensions by composition lengths

Left exactness of Hom in either variable bounds the Hom dimension along
a short exact sequence. Over an algebraically closed field, Schur's lemma
then gives the product of the lengths of the source and target as a bound.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Module
open scoped Classical
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]

/-- Maps from any object to a short exact sequence are left exact. -/
theorem finrank_hom_shortExact_le (P : C) (S : ShortComplex C) (hS : S.ShortExact) :
    finrank k (P ⟶ S.X₂) ≤ finrank k (P ⟶ S.X₁) + finrank k (P ⟶ S.X₃) := by
  let := hS.mono_f
  let i := Linear.rightComp k P S.f
  let q := Linear.rightComp k P S.g
  have hi : Function.Injective i := fun _ _ h => (cancel_mono S.f).1 h
  have ker_eq : q.ker = i.range := by
    ext f
    refine ⟨fun h => hS.exact.lift' f h, ?_⟩
    rintro ⟨g, rfl⟩
    simp [q, i, LinearMap.mem_ker, Category.assoc]
  have eq := q.finrank_range_add_finrank_ker
  rw [ker_eq, LinearMap.finrank_range_of_inj hi] at eq
  have le := Submodule.finrank_le q.range
  omega

/-- Maps from a short exact sequence into any object are left exact. -/
theorem finrank_shortExact_hom_le (P : C) (S : ShortComplex C) (hS : S.ShortExact) :
    finrank k (S.X₂ ⟶ P) ≤ finrank k (S.X₁ ⟶ P) + finrank k (S.X₃ ⟶ P) := by
  let := hS.epi_g
  let i := Linear.leftComp k P S.g
  let q := Linear.leftComp k P S.f
  have hi : Function.Injective i := fun _ _ h => (cancel_epi S.g).1 h
  have ker_eq : q.ker = i.range := by
    ext f
    refine ⟨fun h => hS.exact.desc' f h, ?_⟩
    rintro ⟨g, rfl⟩
    simp [q, i, LinearMap.mem_ker, ← Category.assoc]
  have eq := q.finrank_range_add_finrank_ker
  rw [ker_eq, LinearMap.finrank_range_of_inj hi] at eq
  have le := Submodule.finrank_le q.range
  omega

/-- A Hom space between two objects has dimension at most the product
of their Jordan–Hölder lengths, without assuming semisimplicity. -/
theorem ObjectCompositionSeries.finrank_hom_le [IsAlgClosed k] {X Y : C}
    (s : ObjectCompositionSeries X) (t : ObjectCompositionSeries Y) :
    finrank k (X ⟶ Y) ≤ s.length * t.length := by
  have simple_bound {P : C} [Simple P] {W : C} (u : ObjectCompositionSeries W) :
      finrank k (P ⟶ W) ≤ u.length := by
    induction u with
    | zero h =>
      let : Subsingleton (P ⟶ _) := ⟨h.eq_of_tgt⟩
      simp [Module.finrank_zero_of_subsingleton]
    | snoc S ex simple prev ih =>
      have := finrank_hom_shortExact_le k P S ex
      have schur : finrank k (P ⟶ S.X₃) ≤ 1 := by
        rw [finrank_hom_simple_simple k]
        split <;> decide
      simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors] at *
      omega
  induction s with
  | zero h =>
    let : Subsingleton (_ ⟶ Y) := ⟨h.eq_of_src⟩
    simp [Module.finrank_zero_of_subsingleton]
  | snoc S ex simple prev ih =>
    have h := finrank_shortExact_hom_le k Y S ex
    have hs := simple_bound (P := S.X₃) t
    have step : (ObjectCompositionSeries.snoc S ex simple prev).length = prev.length + 1 := by
      simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]
    rw [step, Nat.add_mul, one_mul]
    exact h.trans (Nat.add_le_add ih hs)

end CatLib
