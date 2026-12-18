/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:53:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuadraticOrbit

/-! # Descent through rank-two generators

There is no restriction on the rank of the ambient category or on
the number of generators. Only the acting subring at one stage needs
to be contained in the ring they generate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "I" => SimpleClass C

namespace Tower

theorem reach_trans {x y z : I} (r : Reachable C x y) (s : Reachable C y z) :
    Reachable C x z := by
  intro V hx hz
  by_cases h : y ∈ V
  · exact r V hx h
  exact s V h hz

theorem reach_generated {G : Set I}
    (gen : ∀ a ∈ G, ∀ i j, (B).Occurs a i j → Reachable C i j ∧ Reachable C j i)
    {a : I} (ha : (B).Generated G a) (x y : I) (occ : (B).Occurs a x y) :
    Reachable C x y := by
  let P (b : I) := ∀ i j, (B).Occurs b i j → Reachable C i j ∧ Reachable C j i
  have h : P a := by
    clear occ
    induction ha with
    | of_mem m => exact gen _ m
    | @unit b m =>
      have e : b = fusionUnitClass ℂ := by
        by_contra ne
        have u : (B).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
        rw [← u,Module.Basis.repr_self,Finsupp.single_eq_of_ne ne] at m
        exact m rfl
      subst b
      intro i j ij
      obtain rfl := ((B).occurs_unit_left (fusionClassBasis_unit ℂ) _ _).mp ij
      exact ⟨fun _ hi hj => (hi hj).elim,fun _ hi hj => (hi hj).elim⟩
    | @dual b _ ih =>
      intro i j ij
      exact (ih j i (((B).occurs_left_dual b j i).mpr ij)).symm
    | @mul b c z _ _ bc p q =>
      intro i j ij
      obtain ⟨k,hk,e⟩ := ((B).occurs_assoc b c i j).mp ⟨z,bc,ij⟩
      have h₁ := q i k hk
      have h₂ := p k j e
      exact ⟨reach_trans h₁.1 h₂.1,reach_trans h₂.2 h₁.2⟩
  exact (h x y occ).1

theorem reach_quadratic {a x y : I}
    (ha : (B).Generated {b | Quadratic C b} a) (h : (B).Occurs a x y) :
    Reachable C x y := by
  refine reach_generated ?_ ha _ _ h
  intro b hb i j e
  refine ⟨quadratic_reachable C hb e,quadratic_reachable C hb ?_⟩
  have eq : (B).dual b = b := hb.2.1
  simpa only [eq] using ((B).occurs_left_dual b i j).mp e

theorem small_stage {n : ℕ}
    (small : ∀ a ∈ (B).upperCentralSeries n, ∀ b ∈ (B).upperCentralSeries n,
      a ≠ fusionUnitClass ℂ → b ≠ fusionUnitClass ℂ → a = b) :
    (B).upperCentralSeries n ⊆ (B).Generated {a | Quadratic C a} := by
  intro a ha
  let u := fusionUnitClass (C := C) ℂ
  have eu : (B).basis u = 1 := fusionClassBasis_unit ℂ
  by_cases e : a = u
  · subst a
    exact .unit (by rw [← eu]; simp)
  have cl := closed_stage (B) n
  refine .of_mem ⟨e,small _ (cl.dual ha) _ ha ?_ e,?_⟩
  · intro h
    have g := congrArg (B).dual h
    have du : (B).dual u = u := (B).basis.injective
      (by rw [← (B).anti_basis,eu,map_one,MulOpposite.unop_one])
    rw [(B).dual_involutive,du] at g
    exact e g
  · intro l h
    exact or_iff_not_imp_left.mpr fun ne => small _ (cl.mul ha ha h) _ ha ne e

end Tower

open Tower

theorem global_div_norm_of_quadratic_stage {n : ℕ}
    (gen : (B).upperCentralSeries n ⊆ (B).Generated {a | Quadratic C a})
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ u) := by
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s (SimpleClass.of X)) u]
  apply global_ratio C s n
  rintro y ⟨a,ha,h⟩
  exact reach_quadratic (gen ha) h

theorem divisibility_of_quadratic_stage {n : ℕ}
    (gen : (B).upperCentralSeries n ⊆ (B).Generated {a | Quadratic C a}) :
    Divisibility C := by
  intro s X _ u
  rw [sq,mul_div_assoc]
  exact (intrinsicDimension_isIntegral s).mul (global_div_norm_of_quadratic_stage gen s X u)

/-- It suffices for one stage to have at most one nonunit simple. -/
theorem divisibility_of_small_stage {n : ℕ}
    (small : ∀ a ∈ (B).upperCentralSeries n, ∀ b ∈ (B).upperCentralSeries n,
      a ≠ fusionUnitClass ℂ → b ≠ fusionUnitClass ℂ → a = b) :
    Divisibility C :=
  divisibility_of_quadratic_stage (small_stage small)

end CatLib.Frobenius
