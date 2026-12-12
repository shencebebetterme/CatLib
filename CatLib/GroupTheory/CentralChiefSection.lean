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

/-- A minimal G-normal section in the center of K/A. -/
theorem exists_central_chief_section [Finite E] [Group.IsNilpotent K]
    (ak : A < K) (kg : K ≤ G) (na : G ≤ normalizer (A : Set E))
    (nk : G ≤ normalizer (K : Set E)) :
    ∃ B : Subgroup E, A < B ∧ B ≤ K ∧ G ≤ normalizer (B : Set E) ∧ ⁅K,B⁆ ≤ A ∧
      ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C := by
  classical
  have ex : ∃ n, K.lowerCentralSeries n ≤ A :=
    ⟨_, (lowerCentralSeries_eq_bot_of_nilpotencyClass_le (S := K) le_rfl).le.trans bot_le⟩
  obtain ⟨n, hit, outside⟩ : ∃ n, K.lowerCentralSeries (n+1) ≤ A ∧ ¬ K.lowerCentralSeries n ≤ A := by
    have suc : Nat.find ex ≠ 0 := fun eq => ak.not_ge (by
      have h := Nat.find_spec ex
      rwa [eq, lowerCentralSeries_zero] at h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero suc
    exact ⟨n, by simpa only [hn] using Nat.find_spec ex, Nat.find_min ex (by omega)⟩
  let L := K.lowerCentralSeries n
  have lk : L ≤ K := K.lowerCentralSeries_antitone (Nat.zero_le n)
  have nl := normalizes_lowerCentralSeries nk n
  have prod : G ≤ normalizer ((L ⊔ A : Subgroup E) : Set E) :=
    (le_inf nl na).trans (inf_normalizer_le_normalizer_sup _ _)
  have big : A < L ⊔ A := lt_of_le_not_ge le_sup_right
    (fun le => outside (le_sup_left.trans le))
  obtain ⟨B, ⟨ab, bl, nb⟩, minB⟩ :=
    (Set.toFinite {B : Subgroup E | A < B ∧ B ≤ L ⊔ A ∧ G ≤ normalizer (B : Set E)}).exists_minimal
      ⟨L ⊔ A, big, le_rfl, prod⟩
  refine ⟨B, ab, bl.trans (sup_le lk ak.le), nb, ?_,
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
    (hit (commutator_mem_commutator hy hx))

end CatLib
