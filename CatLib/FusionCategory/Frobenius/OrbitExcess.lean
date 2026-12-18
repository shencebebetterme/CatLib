/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:13:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FaithfulOrbit
public import CatLib.FusionCategory.Frobenius.TwistTranslation

/-! # Divisibility with at most two labels in excess of the orbit count

An adjoint stage of rank at most two suffices for every orbit. At
rank three it suffices for its own labels by the categorical rank-three
theorem. With at most two labels in excess of the number of orbits,
the remaining orbits are then singletons.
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

theorem unit_piece (n : ℕ) :
    piece C n (fusionUnitClass ℂ) = (B).upperCentralSeries n := by
  have e : (B).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
  ext i
  constructor
  · rintro ⟨j,hj,occ⟩
    exact ((B).occurs_unit_right e j i).mp occ ▸ hj
  exact fun hi => ⟨i,hi,((B).occurs_unit_right e i i).mpr rfl⟩

theorem of_small_unit_piece {n : ℕ}
    (small : (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card ≤ 3)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (inside : x ∈ piece C n (fusionUnitClass ℂ)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  rw [unit_piece] at small inside
  let S := Local.generated x.rep
  let E := ClosedSimpleClasses.generated ℂ ((B).upperCentralSeries n)
  have le : S ≤ E := (Local.generated_le_iff E _).mpr
    ((E.simple_rep x).mpr (BasedRingData.Generated.of_mem inside))
  apply of_generated_simple s x.rep
  intro _ i _
  let A := Finset.univ.filter (· ∈ (B).upperCentralSeries n)
  let f : SimpleClass S.Category → ↥A := fun j =>
    ⟨(S.simpleEquiv j).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (B).generated_subset (closed_stage (B) n) (Set.Subset.refl _) (le (S.simpleEquiv j).2)⟩⟩
  have inj : Function.Injective f := fun _ _ eq =>
    S.simpleEquiv.injective (Subtype.ext (congrArg (fun j : ↥A => j.val) eq))
  have card : Fintype.card (SimpleClass S.Category) ≤ 3 := by
    apply (Fintype.card_le_of_injective f inj).trans
    rw [Fintype.card_coe]
    exact small
  exact divisibility_of_rank_le_three card _ i.rep _

/-- Count distinct label sets, with no need to choose representatives. -/
def orbitCount (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (n : ℕ) : ℕ := (Finset.univ.image (piece C n)).card

theorem piece_eq_iff (n : ℕ) (i j : I) : piece C n i = piece C n j ↔ i ∈ piece C n j := by
  constructor
  · intro e
    rw [← e]
    exact self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_stage (B) n) i
  exact orbit_eq (B) (closed_stage (B) n)

/-- If three labels are already accounted for by the unit orbit, any
additional repetition outside it would exceed the available rank. -/
theorem excess_two {n : ℕ} (bound : Fintype.card I ≤ orbitCount C n + 2) :
    let U := Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))
    U.card ≤ 3 ∧ (3 ≤ U.card → Set.InjOn (piece C n) (↑Uᶜ : Set I)) := by
  intro U
  let T := Uᶜ.image (piece C n)
  have sub : Finset.univ.image (piece C n) ⊆ insert (piece C n (fusionUnitClass ℂ)) T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    by_cases h : i ∈ U
    · exact Finset.mem_insert.mpr (Or.inl ((piece_eq_iff _ _ _).mpr (Finset.mem_filter.mp h).2))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_compl.mpr h,rfl⟩))
  have a : orbitCount C n ≤ T.card + 1 :=
    (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have b : T.card ≤ Uᶜ.card := Finset.card_image_le
  have c := Finset.card_add_card_compl U
  refine ⟨by omega,fun full => Finset.injOn_of_card_image_eq ?_⟩
  change T.card = Uᶜ.card
  omega

end Tower

theorem divisibility_of_orbit_excess {n : ℕ}
    (bound : Fintype.card I ≤ orbitCount C n + 2) : Divisibility C := by
  let U := Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))
  have mem (i : I) : i ∈ U ↔ i ∈ (B).upperCentralSeries n := by simp [U,unit_piece]
  obtain ⟨small,inj⟩ := excess_two bound
  by_cases low : U.card ≤ 2
  · apply divisibility_of_small_stage (n := n)
    have unit : fusionUnitClass ℂ ∈ U := (mem _).mpr ((closed_stage (B) n).unit
      (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp))
    have card : (U.erase (fusionUnitClass ℂ)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem unit]; omega
    intro a ha b hb na nb
    exact Finset.card_le_one.mp card a (Finset.mem_erase.mpr ⟨na,(mem a).mpr ha⟩)
      b (Finset.mem_erase.mpr ⟨nb,(mem b).mpr hb⟩)
  intro s X _ u
  let x := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  by_cases hx : x ∈ U
  · exact of_small_unit_piece small s x (Finset.mem_filter.mp hx).2
  apply of_multiple s
  apply integer_multiple s (n := n)
  intro y hy
  have eq := (piece_eq_iff n y x).mpr hy
  have out : y ∉ U := by
    intro h
    apply hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(piece_eq_iff _ _ _).mp
      (eq.symm.trans ((piece_eq_iff _ _ _).mpr (Finset.mem_filter.mp h).2))⟩
  have e : y = x := inj (Nat.lt_of_not_ge low) (Finset.mem_compl.mpr out) (Finset.mem_compl.mpr hx) eq
  rw [e]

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
