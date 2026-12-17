/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:30:46 +08:00
-/
module

public import CatLib.NumberTheory.UnitDependence
public import CatLib.NumberTheory.UnitMerge

/-!
# Proper unit equations from linear subspace covers

The covering hypothesis concerns *all* solutions and can leave infinitely many
points on each hyperplane. A minimal vanishing relation fixes a ratio up to
finitely many choices by induction. Merging the corresponding coordinates
gives a second, smaller proper equation. This argument needs neither places
nor a height function, so it applies to any multiplicative subgroup of a field.

See Evertse and van der Poorten–Schlickewei on unit equations, and
Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*, §3.2.
-/

@[expose] public section
namespace CatLib.UnitEquation

variable {K I : Type*} [Field K] {G : Subgroup Kˣ} {s : Finset I} {a : I → K}

/-- Possible values of the active coordinates of the proper solutions. -/
def entries (G : Subgroup Kˣ) (s : Finset I) (a : I → K) : Set G :=
  {z | ∃ x : I → G, Proper s a x ∧ ∃ i ∈ s, x i = z}

theorem Proper.coefficient_ne_zero {x : I → G} (h : Proper s a x) {i : I} (hi : i ∈ s) :
    a i ≠ 0 := by
  intro e
  exact h.2 {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i) (by simp [e])

theorem entries_finite_of_card_le_one (h : s.card ≤ 1) :
    (entries G s a).Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, i, hi, rfl⟩ _ ⟨y, hy, j, hj, rfl⟩
  obtain rfl := Finset.card_le_one.mp h i hi j hj
  have ne := hx.coefficient_ne_zero hi
  have e := hx.1.trans hy.1.symm
  rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun l hl => Finset.card_le_one.mp h l hl i hi⟩,
      Finset.sum_singleton, Finset.sum_singleton] at e
  exact Subtype.ext (Units.ext (mul_left_cancel₀ ne e))

/-- A nontrivial homogeneous dependency on a row restricts at least one
ratio to a finite set, uniform over the finitely many possible dependencies. -/
theorem finite_ratios (L : Set (I → K)) (hL : L.Finite)
    (ih : ∀ t ⊂ s, ∀ b : I → K, (entries G t b).Finite) :
    ∃ R : Set G, R.Finite ∧ ∀ x : I → G, ∀ b ∈ L,
      (∃ i ∈ s, b i ≠ 0) → (∑ i ∈ s, b i * value x i) = 0 →
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x j / x i ∈ R := by
  classical
  let S := {t : Finset I | t ⊂ s}
  have hS : S.Finite := s.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr h.1
  let R := ⋃ b ∈ L, ⋃ i ∈ (s : Set I), ⋃ t ∈ S, entries G t (fun j => -b j / b i)
  have hR : R.Finite := hL.biUnion fun b _ => s.finite_toSet.biUnion fun i _ =>
    hS.biUnion fun t ht => ih t ht _
  refine ⟨R, hR, fun x b hb hn hz => ?_⟩
  obtain ⟨i, hi, t, ht, hit, ⟨j, hj⟩, hp⟩ := exists_ratio_equation s b x hn hz
  have hs : t ∈ S := ⟨ht, fun h => hit (h hi)⟩
  refine ⟨i, hi, j, ht hj, fun e => hit (e.symm ▸ hj), ?_⟩
  exact Set.mem_biUnion hb (Set.mem_biUnion hi (Set.mem_biUnion hs ⟨_, hp, j, hj, rfl⟩))

/-- A subspace cover in every smaller arity suffices for finiteness of the
values of all active coordinates of proper solutions. -/
theorem HyperplaneCover.finite_entries (cover : HyperplaneCover G I) (s : Finset I)
    (a : I → K) : (entries G s a).Finite := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hs : 1 < s.card
    · by_cases ha : ∀ i ∈ s, a i ≠ 0
      · obtain ⟨L, hL, hl⟩ := cover s hs a ha
        obtain ⟨R, hR, hr⟩ := finite_ratios L hL ih
        let V (i j : I) (r : G) := entries G (s.erase j) (Function.update a i (a i + a j * r.val.val))
        let W := ⋃ i ∈ (s : Set I), ⋃ j ∈ (s : Set I), ⋃ r ∈ R,
          V i j r ∪ (fun z => r * z) '' V i j r
        have hW : W.Finite := s.finite_toSet.biUnion fun i _ => s.finite_toSet.biUnion fun j hj =>
          hR.biUnion fun r _ => by
            have hv : (V i j r).Finite := ih _ (Finset.erase_ssubset hj) _
            exact hv.union (hv.image _)
        apply hW.subset
        rintro _ ⟨x, hx, l, hls, rfl⟩
        obtain ⟨b, hb, hn, hz⟩ := hl x hx.1
        obtain ⟨i, hi, j, hj, ne, hratio⟩ := hr x b hb hn hz
        refine Set.mem_biUnion hi (Set.mem_biUnion hj (Set.mem_biUnion hratio ?_))
        have hm := hx.merge hi hj ne (r := x j / x i) rfl
        by_cases e : l = j
        · subst l
          exact Or.inr ⟨x i, ⟨x, hm, i, Finset.mem_erase.mpr ⟨ne, hi⟩, rfl⟩, div_mul_cancel _ _⟩
        · exact Or.inl ⟨x, hm, l, Finset.mem_erase.mpr ⟨e, hls⟩, rfl⟩
      · exact Set.finite_empty.subset fun _ ⟨_, hx, _⟩ => (ha fun _ hi => hx.coefficient_ne_zero hi).elim
    · exact entries_finite_of_card_le_one (le_of_not_gt hs)

/-- The proper unit equation theorem under the linear covering conclusion
of the subspace theorem. -/
theorem HyperplaneCover.finite_properUnitSolutions [Fintype I] (cover : HyperplaneCover G I) :
    (properUnitSolutions G I).Finite := by
  have h := cover.finite_entries Finset.univ (fun _ => 1)
  apply (Set.Finite.pi fun _ : I => h).subset
  exact fun x hx i _ => ⟨x, proper_one_iff.mpr hx, i, Finset.mem_univ i, rfl⟩

end CatLib.UnitEquation
