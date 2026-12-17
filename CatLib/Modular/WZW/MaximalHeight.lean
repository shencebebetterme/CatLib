/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:45:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeOne
public import CatLib.Modular.WZW.HighestLine

/-! # Maximal integral weights of type-one representations

An upward divided power strictly raises the pivot height. At a maximal
height all upward divided powers vanish. The integral rank-one string
then gives dominance and the sharp bound on downward divided powers,
even when the weight occurs with multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Limits QuantumGroup QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (X : t.TypeOneModules k)
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k

/-- The underlying graded representation of a simple type-one object is simple. -/
theorem simple_underlying [Simple X] : Simple X.obj := by
  let P := typeOne (t.quantumDatum k)
  constructor
  intro Y f _
  let Z : t.TypeOneModules k := ⟨Y, HasIntegralWeights.of_mono X.property f⟩
  let g : Z ⟶ X := P.homMk f
  let : P.ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  let : Mono g := P.ι.mono_of_mono_map (show Mono (P.ι.map g) from inferInstanceAs (Mono f))
  change IsIso (P.ι.map g) ↔ P.ι.map g ≠ 0
  rw [isIso_iff_of_reflects_iso g P.ι, ne_eq, P.ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]

variable {d : Fin t.rank → ℤ} {x : X.obj.obj.V}

/-- Nonzero homogeneous vectors witness degrees in the chosen weight basis. -/
theorem degree_of_proj (hx : X.obj.p.proj d x = x) (hn : x ≠ 0) :
    ∃ i, X.obj.p.degree i = d := by
  by_contra! h
  apply hn
  apply X.obj.p.basis.ext_elem
  intro i
  have e := X.obj.p.proj_repr d x i
  rw [hx, ite_eq_right (h i)] at e
  rw [e, map_zero, Finsupp.zero_apply]

theorem highestAt_of_height (hx : X.obj.p.proj d x = x)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height d) (i : I) :
    X.obj.HighestAt i d x := by
  refine ⟨X.property d x hx, ?_⟩
  intro n hn
  by_contra ne
  obtain ⟨j,hj⟩ := degree_of_proj X ((X.property d x hx).shift .pos i n).proj ne
  have he : displacement (D) .pos i n = -(displacement (D) .neg i n) := by
    ext l
    simp [displacement]
  have hj' := hm j
  rw [hj, he, map_add, map_neg] at hj'
  have := t.height_lower k i n hn
  omega

/-- An arbitrary homogeneous nonzero vector of maximal height is dominant. -/
theorem dominant_of_height (hx : X.obj.p.proj d x = x) (hn : x ≠ 0)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height d) (i : I) : 0 ≤ d i :=
  (highestAt_of_height X hx hm i).nonneg hn

/-- A maximal-height vector of specified alcove degree is a bounded highest vector. -/
theorem highest_of_degree {ℓ : ℕ} (a : Weight t ℓ) (hx : X.obj.p.proj a.degree x = x) (hn : x ≠ 0)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height a.degree) :
    GradedHighest a.val X.obj x := by
  refine ⟨⟨⟨X.obj.hasWeight_of_proj hx, ?_⟩, ?_⟩,hn,hx⟩
  · exact fun i => (highestAt_of_height X hx hm i).killed
  · exact fun i => (highestAt_of_height X hx hm i).lower_zero (m := a.val i) rfl

theorem exists_max_height (hn : ¬ IsZero X) :
    ∃ i, ∀ j, t.height (X.obj.p.degree j) ≤ t.height (X.obj.p.degree i) := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  have h : (Finset.univ : Finset X.obj.Index).Nonempty := by
    by_contra ne
    apply hn
    apply (IsZero.iff_id_eq_zero X).mpr
    apply (typeOne (D)).ι.map_injective
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    apply X.obj.p.basis.ext
    intro i
    exact (ne ⟨i, Finset.mem_univ _⟩).elim
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => t.height (X.obj.p.degree i)) h
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

end CatLib.WZW.DynkinType
