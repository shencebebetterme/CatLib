/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:07:45 +08:00
-/
module

public import CatLib.GroupTheory.FiniteAssociators

/-! # A cyclic obstruction to lifting pointed associators -/

@[expose] public section
noncomputable section
namespace CatLib

variable {G A B : Type*} [Group G] [Fintype G] [CommGroup A] [CommGroup B]

/-- The product of the associator over all possible middle degrees. -/
def associatorCycle (ω : G → G → G → A) (x : G) : A := ∏ g, ω x g x

omit [Group G] in
theorem associatorCycle_map (f : A →* B) (ω : G → G → G → A) (x : G) :
    associatorCycle (fun a b c => f (ω a b c)) x = f (associatorCycle ω x) :=
  (map_prod f _ _).symm

/-- A change of basis contributes two telescoping products. -/
theorem associatorCycle_coboundary (j : G → G → A) (x : G) :
    associatorCycle (associatorCoboundary j) x = 1 := by
  have hl : ∏ g, j (x*g) x = ∏ g, j g x :=
    Equiv.prod_comp (Equiv.mulLeft x) (fun g => j g x)
  have hr : ∏ g, j x (g*x) = ∏ g, j x g := Equiv.prod_comp (Equiv.mulRight x) (j x)
  simp only [associatorCycle,associatorCoboundary,Finset.prod_div_distrib,
    Finset.prod_mul_distrib,hl,hr,div_self']

theorem IsAssociatorGauge.cycle_eq {ω η : G → G → G → A} {j : G → G → A}
    (h : IsAssociatorGauge ω η j) (x : G) : associatorCycle ω x = associatorCycle η x := by
  rw [associatorCycle]
  simp only [h x _ x,Finset.prod_mul_distrib]
  exact (congrArg (associatorCycle η x * ·) (associatorCycle_coboundary j x)).trans (mul_one _)

/-- The invariant takes values in roots of unity. -/
theorem IsAssociatorCocycle.cycle_pow_card {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω) (x : G) :
    associatorCycle ω x ^ Fintype.card G = 1 := by
  rw [associatorCycle,← Finset.prod_pow]
  simp only [h.pow_card]
  exact associatorCycle_coboundary _ _

end CatLib
