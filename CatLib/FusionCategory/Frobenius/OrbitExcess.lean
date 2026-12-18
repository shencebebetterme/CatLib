/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:13:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankThreeStage
public import CatLib.FusionCategory.Frobenius.TwistTranslation

/-! # Divisibility with at most two labels in excess of the orbit count

The unit orbit bounds the stage rank. Repetitions on disjoint orbits
give additional lower bounds on the ambient rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Tower
local notation "γ" => fusionUniversalGrading ℂ C

theorem degree_of_terminal {n : ℕ} (stable : Stable C n) {i j : I} (h : j ∈ piece C n i) :
    (γ).degree j = (γ).degree i := by
  let R := fusionBasedRingData (C := C) ℂ
  obtain ⟨a,ha,occ⟩ := h
  have neutral : (γ).degree a = 1 := by
    apply (R.universalDegree_eq_one_iff (fusionBasedRingData_isFusion ℂ).2 a).mpr
    rw [← stable] at ha
    refine R.generated_subset (closed_ad R Set.univ) ?_ ha
    rintro l ⟨u,_,hu⟩
    exact .of_mem ⟨u,Set.mem_univ _,hu⟩
  rw [(γ).mul_degree a i j occ,neutral,one_mul]

theorem disjoint_terminal {n : ℕ} (stable : Stable C n)
    (i : I) (gen : IsTensorGenerator i.rep) (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    Disjoint (piece C n i) (piece C n (fusionUnitClass ℂ)) := by
  refine Set.disjoint_left.mpr fun j hi hu => generator_nontrivial i gen two ?_
  rw [← degree_of_terminal stable hi,degree_of_terminal stable hu]
  exact (γ).degree_unit

/-- Count distinct label sets, with no need to choose representatives. -/
def orbitCount (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (n : ℕ) : ℕ := (Finset.univ.image (piece C n)).card

theorem piece_eq_iff (n : ℕ) (i j : I) : piece C n i = piece C n j ↔ i ∈ piece C n j := by
  constructor
  · intro e
    rw [← e]
    exact self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_stage (B) n) i
  exact orbit_eq (B) (closed_stage (B) n)

/-- Every repetition outside a chosen subset of the unit orbit costs
another label in excess of the orbit count. -/
theorem excess_bound {n k : ℕ} {U : Finset I}
    (mem : ∀ i ∈ U, i ∈ piece C n (fusionUnitClass ℂ))
    (bound : Fintype.card I ≤ orbitCount C n + k) :
    U.card ≤ k+1 ∧ (k+1 ≤ U.card → Set.InjOn (piece C n) (↑Uᶜ : Set I)) := by
  let T := Uᶜ.image (piece C n)
  have sub : Finset.univ.image (piece C n) ⊆ insert (piece C n (fusionUnitClass ℂ)) T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    by_cases h : i ∈ U
    · exact Finset.mem_insert.mpr (Or.inl ((piece_eq_iff _ _ _).mpr (mem i h)))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_compl.mpr h,rfl⟩))
  have a : orbitCount C n ≤ T.card + 1 :=
    (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have b : T.card ≤ Uᶜ.card := Finset.card_image_le
  have c := Finset.card_add_card_compl U
  refine ⟨by omega,fun full => Finset.injOn_of_card_image_eq ?_⟩
  change T.card = Uᶜ.card
  omega

/-- If three labels are already accounted for by the unit orbit, any
additional repetition outside it would exceed the available rank. -/
theorem excess_two {n : ℕ} (bound : Fintype.card I ≤ orbitCount C n + 2) :
    let U := Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))
    U.card ≤ 3 ∧ (3 ≤ U.card → Set.InjOn (piece C n) (↑Uᶜ : Set I)) :=
  excess_bound (fun _ h => (Finset.mem_filter.mp h).2) bound

theorem divisibility_of_stage_le_two {n : ℕ}
    (low : (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card ≤ 2) :
    Divisibility C := by
  let U := Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))
  have mem (i : I) : i ∈ U ↔ i ∈ (B).upperCentralSeries n := by simp [U,unit_piece]
  change U.card ≤ 2 at low
  apply divisibility_of_small_stage (n := n)
  have unit : fusionUnitClass ℂ ∈ U := (mem _).mpr ((closed_stage (B) n).unit
    (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp))
  have card : (U.erase (fusionUnitClass ℂ)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem unit]; omega
  intro a ha b hb na nb
  exact Finset.card_le_one.mp card a (Finset.mem_erase.mpr ⟨na,(mem a).mpr ha⟩)
    b (Finset.mem_erase.mpr ⟨nb,(mem b).mpr hb⟩)

theorem terminal_subset {n : ℕ} (hn : Stable C n) (m : ℕ) (x : I) :
    piece C n x ⊆ piece C m x := by
  have le : (B).upperCentralSeries n ⊆ (B).upperCentralSeries m := by
    induction m with
    | zero => exact Set.subset_univ _
    | succ m ih =>
      unfold Stable at hn
      rw [← hn]
      apply (B).generated_subset (closed_stage (B) (m+1))
      rintro j ⟨i,hi,h⟩
      exact BasedRingData.Generated.of_mem ⟨i,ih hi,h⟩
  rintro i ⟨a,ha,h⟩
  exact ⟨a,le ha,h⟩

/-- In degree two, repetition on the generator orbit contributes to the
excess at every stage, even before the orbits have stopped splitting. -/
theorem terminal_excess {n : ℕ} (hn : Stable C n) (x : I) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (large : 4 ≤ (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card)
    {y : I} (hy : y ∈ piece C n x) (ne : y ≠ x) (m : ℕ) :
    orbitCount C m + 4 ≤ Fintype.card I := by
  by_contra! low
  let U := Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))
  have outside {j} (h : j ∈ piece C n x) : j ∈ Uᶜ :=
    Finset.mem_compl.mpr fun hu => Set.disjoint_left.mp (disjoint_terminal hn x gen two) h
      (Finset.mem_filter.mp hu).2
  have inj := (excess_bound (n := m) (k := 3) (U := U)
    (fun i hi => terminal_subset hn m _ (Finset.mem_filter.mp hi).2) (by omega)).2 large
  have hx := (piece_eq_iff n x x).mp rfl
  exact ne (inj (outside hy) (outside hx) ((piece_eq_iff m y x).mpr (terminal_subset hn m x hy)))

end Tower

/-- Theorem 1.1 for arbitrary ambient rank if any adjoint stage has rank at most three. -/
theorem divisibility_of_stage_le_three {n : ℕ}
    (small : (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card ≤ 3) :
    Divisibility C := by
  rcases small.eq_or_lt with eq | lt
  · exact divisibility_of_rank_three_stage eq
  exact divisibility_of_stage_le_two (n := n) (by omega)

namespace Tower

theorem of_small_unit_piece {n : ℕ}
    (small : (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card ≤ 3)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (_inside : x ∈ piece C n (fusionUnitClass ℂ)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  exact divisibility_of_stage_le_three small s x.rep (s x)

end Tower

theorem divisibility_of_orbit_excess {n : ℕ}
    (bound : Fintype.card I ≤ orbitCount C n + 2) : Divisibility C := by
  exact divisibility_of_stage_le_three (n := n) (excess_two bound).1

theorem Tower.grading_le_orbits {n : ℕ} (stable : Stable C n) :
    Nat.card (fusionUniversalGradingGroup ℂ C) ≤ orbitCount C n := by
  let U := fusionUniversalGradingGroup ℂ C
  choose i hi using fusionUniversalGrading_faithful ℂ C
  let T := Finset.univ.image (piece C n)
  let f : U → ↥T := fun g => ⟨piece C n (i g),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have inj : Function.Injective f := by
    intro g h e
    have eq : piece C n (i g) = piece C n (i h) := congrArg (fun a : ↥T => a.val) e
    exact (hi g).symm.trans ((degree_of_terminal stable ((piece_eq_iff _ _ _).mp eq)).trans (hi h))
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe] at le
  exact le

/-- In particular every fusion category of rank at most two more
than the order of its universal grading satisfies Theorem 1.1. -/
theorem divisibility_of_graded_rank
    (bound : Fintype.card I ≤ Nat.card (fusionUniversalGradingGroup ℂ C) + 2) :
    Divisibility C := by
  obtain ⟨n,stable⟩ := exists_stable C
  exact divisibility_of_orbit_excess (bound.trans (Nat.add_le_add_right (grading_le_orbits stable) 2))

end CatLib.Frobenius
