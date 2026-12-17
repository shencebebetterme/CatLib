/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:28:18 +08:00
-/
module

public import Mathlib.GroupTheory.Nilpotent

/-! # Central chief sections in a nilpotent normal subgroup

The last term of the lower central series not contained in A gives
a central section above A. Pass to a minimal normal section there.
All normality statements are relative to G in the common ambient group.
-/

public section
namespace CatLib
open Subgroup
open scoped commutatorElement

variable {E : Type*} [Group E] {G A K : Subgroup E}

/-- Normality in G passes to every lower central subgroup. -/
theorem normalizes_lowerCentralSeries (nk : G ≤ normalizer (K : Set E)) (n : ℕ) :
    G ≤ normalizer (K.lowerCentralSeries n : Set E) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq, map_lowerCentralSeries,
    mem_normalizer_iff_map_conj_eq.mp (nk hg)]

/-- A central chief section inside any nontrivial normal section of K/A. -/
theorem exists_central_chief_section_le [Finite E] [Group.IsNilpotent K]
    {D : Subgroup E} (ak : A < D) (dk : D ≤ K) (nd : G ≤ normalizer (D : Set E))
    (kg : K ≤ G) (na : G ≤ normalizer (A : Set E))
    (nk : G ≤ normalizer (K : Set E)) :
    ∃ B : Subgroup E, A < B ∧ B ≤ D ∧ G ≤ normalizer (B : Set E) ∧ ⁅K,B⁆ ≤ A ∧
      ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C := by
  classical
  have ex : ∃ n, D ⊓ K.lowerCentralSeries n ≤ A :=
    ⟨_, inf_le_right.trans ((lowerCentralSeries_eq_bot_of_nilpotencyClass_le (S := K) le_rfl).le.trans bot_le)⟩
  obtain ⟨n, hit, outside⟩ : ∃ n, D ⊓ K.lowerCentralSeries (n+1) ≤ A ∧ ¬ D ⊓ K.lowerCentralSeries n ≤ A := by
    have suc : Nat.find ex ≠ 0 := fun eq => ak.not_ge (by
      have h := Nat.find_spec ex
      rwa [eq, lowerCentralSeries_zero, inf_of_le_left dk] at h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero suc
    exact ⟨n, by simpa only [hn] using Nat.find_spec ex, Nat.find_min ex (by omega)⟩
  let L := D ⊓ K.lowerCentralSeries n
  have lk : L ≤ K := inf_le_left.trans dk
  have nl : G ≤ normalizer (L : Set E) := (le_inf nd (normalizes_lowerCentralSeries nk n)).trans
    inf_normalizer_le_normalizer_inf
  have prod : G ≤ normalizer ((L ⊔ A : Subgroup E) : Set E) :=
    (le_inf nl na).trans (inf_normalizer_le_normalizer_sup _ _)
  have big : A < L ⊔ A := lt_of_le_not_ge le_sup_right
    (fun le => outside (le_sup_left.trans le))
  obtain ⟨B, ⟨ab, bl, nb⟩, minB⟩ :=
    (Set.toFinite {B : Subgroup E | A < B ∧ B ≤ L ⊔ A ∧ G ≤ normalizer (B : Set E)}).exists_minimal
      ⟨L ⊔ A, big, le_rfl, prod⟩
  refine ⟨B, ab, bl.trans (sup_le inf_le_left ak.le), nb, ?_,
    fun C nc ac cb => minB ⟨ac, cb.trans bl, nc⟩ cb⟩
  rw [commutator_comm]
  refine (commutator_mono_left bl).trans (commutator_le.mpr ?_)
  intro z hz x hx
  change z ∈ (↑(L ⊔ A) : Set E) at hz
  rw [coe_mul_of_left_le_normalizer_right L A (lk.trans (kg.trans na))] at hz
  obtain ⟨y, hy, a, ha, rfl⟩ := hz
  rw [commutatorElement_mul_left_eq_conj_mul]
  have ax : ⁅a,x⁆ ∈ A :=
    (le_normalizer_iff_commutator_le_left.mp (kg.trans na)) (commutator_mem_commutator ha hx)
  exact A.mul_mem ((mem_normalizer_iff.mp (na (kg (lk hy))) _).mp ax)
    (hit ⟨le_normalizer_iff_commutator_le_left.mp (kg.trans nd)
      (commutator_mem_commutator hy.1 hx), commutator_mem_commutator hy.2 hx⟩)

/-- A minimal G-normal section in the center of K/A. -/
theorem exists_central_chief_section [Finite E] [Group.IsNilpotent K]
    (ak : A < K) (kg : K ≤ G) (na : G ≤ normalizer (A : Set E))
    (nk : G ≤ normalizer (K : Set E)) :
    ∃ B : Subgroup E, A < B ∧ B ≤ K ∧ G ≤ normalizer (B : Set E) ∧ ⁅K,B⁆ ≤ A ∧
      ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C :=
  exists_central_chief_section_le ak le_rfl nk kg na nk

end CatLib