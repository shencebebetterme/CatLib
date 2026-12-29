/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:33:15 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.FusionCategory.Center.HalfBraidingGenerator
public import CatLib.FusionCategory.Center.SelfMonodromy

/-! # Uniqueness of the central lift of the Fibonacci label in adjoint E₈

Write A for the Fibonacci simple, Y for label 3, and X for label 2. The
product AY is simple and Y occurs in YY. Thus every half-braiding on A
is forced on Y. The summands of YY and XY then detect every remaining
simple. This argument applies before choosing a spherical structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "T" => Model.adjointE8.table

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

include h

theorem mixed_product :
    Nonempty ((e 1).rep ⊗ (e 3).rep ≅ (e 2).rep) := by
  let := Fintype.ofEquiv _ e
  apply iso_of_simple_multiplicities ℂ
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  change categoryTable ℂ e 1 3 j = _
  rw [h,e.injective.eq_iff]
  fin_cases j <;> simp <;> decide +kernel

theorem unique_halfBraiding : Subsingleton (HalfBraiding (e 1).rep) := by
  obtain ⟨w⟩ := mixed_product h
  let : Simple ((e 1).rep ⊗ (e 3).rep) := Simple.of_iso w
  have test (i j a : Fin 4) (p : 0 < T i j a) :
      Nonempty (Retract (e a).rep ((e i).rep ⊗ (e j).rep)) := by
    apply ((IsMultifusionCategory.semisimple ℂ _).retract_iff_finrank_pos ℂ).mpr
    change 0 < categoryTable ℂ e i j a
    rwa [h]
  obtain ⟨r⟩ := test 3 3 3 (by decide +kernel)
  obtain ⟨s⟩ := test 3 3 2 (by decide +kernel)
  obtain ⟨t⟩ := test 2 3 1 (by decide +kernel)
  obtain ⟨u⟩ := test 3 3 0 (by decide +kernel)
  constructor
  intro b d
  have y := crossing_eq_of_simple (k := ℂ) b d r
  have yy := crossing_eq_tensor y y
  have x := crossing_eq_retract s yy
  apply halfBraiding_ext_simples (k := ℂ)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j
  · exact crossing_eq_retract u yy
  · exact crossing_eq_retract t (crossing_eq_tensor x y)
  · exact x
  · exact y

theorem monodromy_unique {z w : ℂ} (p : HasCentralMonodromy (e 1).rep z)
    (q : HasCentralMonodromy (e 1).rep w) : z = w := by
  let := unique_halfBraiding h
  apply p.unique q
  change 0 < categoryTable ℂ e 1 1 1
  rw [h]
  decide +kernel

end CatLib.RankFour.AdjointE8
