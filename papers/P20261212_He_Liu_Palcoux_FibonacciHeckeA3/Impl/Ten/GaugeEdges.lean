/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Gauge
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses
public import CatLib.FusionCategory.Fibonacci.Edge
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # The increasing edges of the regular Hecke action

The generator rules determine every increasing edge on either side:
tensoring in the increasing direction produces precisely one simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge
open CategoryTheory MonoidalCategory Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

theorem product_iso (i j k : Label)
    (h : ∀ z, categoryTable ℂ H.e i j z = if z = k then 1 else 0) :
    Nonempty ((H.e i).rep ⊗ (H.e j).rep ≅ (H.e k).rep) := by
  let := SimpleClass.fintype ℂ C
  apply iso_of_simple_multiplicities ℂ
  intro a
  obtain ⟨z, rfl⟩ := H.e.surjective a
  rw [H.e.injective.eq_iff]
  refine (h z).trans ?_
  by_cases e : z = k <;> simp [e]

theorem left_step : ∀ c x,
    rank24.height x < rank24.height (Exchange.left c x) →
    ∀ j, rank24.paths (word x) (generator c) j = if j = Exchange.left c x then 1 else 0 :=
  by decide +kernel

/-- Increasing left edges are isomorphisms `V (cx) ≅ X_c ⊗ V x`. -/
def left_iso (c : Color) (x : Label) (h : rank24.height x < rank24.height (Exchange.left c x)) :
    atLabel H.e (Exchange.left c x) ≅ (H.e (generator c)).rep ⊗ atLabel H.e x := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ H.e
  rw [← H.unit,H.e.symm_apply_apply] at laws
  have prod := H.fusion
  have mul := table_eq_paths laws prod
  exact atIso H.e H.unit _ ≪≫ (product_iso H (generator c) x (Exchange.left c x) (fun j =>
    (mul _ _ _).trans (left_step c x h j))).some.symm ≪≫
    (H.e (generator c)).rep ◁ᵢ (atIso H.e H.unit x).symm

/-- Increasing right edges are isomorphisms `V (xr) ≅ V x ⊗ X_r`. -/
def right_iso (r : Color) (x : Label) (h : rank24.height x < rank24.height (rank24.mate r x)) :
    atLabel H.e (rank24.mate r x) ≅ atLabel H.e x ⊗ (H.e (generator r)).rep := by
  refine atIso H.e H.unit _ ≪≫ (product_iso H x (generator r) (rank24.mate r x) ?_).some.symm ≪≫
    (atIso H.e H.unit x).symm ▷ᵢ (H.e (generator r)).rep
  intro j
  rw [H.fusion]
  simp [Triple.N,not_lt.mpr h.le,eq_comm]

end CatLib.MoritaClassification.RankTen.Path.Gauge
