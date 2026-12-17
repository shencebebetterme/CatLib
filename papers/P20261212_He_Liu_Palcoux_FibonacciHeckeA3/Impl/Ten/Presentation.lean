/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Evaluation
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Restriction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry

/-! # The local presentation of the Hecke regular category

The regular fusion rules supply the identities of the paths' endpoints,
the dimensions of their Hom spaces and the normalizing identifications.
Only the choices of right and left generator splittings in the He–Liu
gauge remain as data. No products of the algebra summands are specified.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path

open CategoryTheory MonoidalCategory Actions
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (fusion : ∀ i c j, categoryTable ℂ e i (generator c) j = rank24.N c i j)

def atLabel (x : Label) : C := if x = 0 then 𝟙_ C else (e x).rep

include unit in
def atIso (x : Label) : atLabel e x ≅ (e x).rep := by
  by_cases h : x = 0
  · subst x
    exact (fusionUnitClassRepIso ℂ).symm ≪≫ eqToIso (congrArg SimpleClass.rep unit.symm)
  rw [atLabel,ite_eq_right h]

/-- Right generator edges. The two maps on any edge split. -/
structure RightEdges where
  into : ∀ r x y, atLabel e y ⟶ atLabel e x ⊗ (e (generator r)).rep
  out : ∀ r x y, atLabel e x ⊗ (e (generator r)).rep ⟶ atLabel e y
  split : ∀ r x y, rgt r x y → into r x y ≫ out r x y = 𝟙 _

include unit in
def regular (R : RightEdges e) : Model C where
  V := atLabel e
  gen r := (e (generator r)).rep
  simple x := Simple.of_iso (atIso e unit x)
  apart x y h f := by
    by_contra ne
    let := Simple.of_iso (atIso e unit x)
    let := Simple.of_iso (atIso e unit y)
    let := isIso_of_hom_simple ne
    have q : SimpleClass.of (e x).rep = SimpleClass.of (e y).rep := SimpleClass.of_eq_iff.mpr
      ⟨(atIso e unit x).symm ≪≫ asIso f ≪≫ atIso e unit y⟩
    rw [SimpleClass.of_rep,SimpleClass.of_rep] at q
    exact h (e.injective q)
  unit := Iso.refl _
  rin := R.into
  rout := R.out
  split := R.split

/-- Right and left generator edges and only their elementary interchanges. -/
structure Presentation (unit : e 0 = fusionUnitClass ℂ) where
  R : RightEdges e
  E : Edges (regular e unit R)

variable (D : Presentation e unit)

include fusion in
theorem sizes : Dimensions (regular e unit D.R) := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ e
  rw [← unit,e.symm_apply_apply] at laws
  have cols := table_eq_paths laws fusion
  intro i j k l
  let h (u : Slot) := atIso e unit (label u)
  refine (Linear.homCongr ℂ (((h i) ⊗ᵢ (h j)) ⊗ᵢ (h k)) (h l)).finrank_eq.trans ?_
  rw [← simple_hom_finrank_swap ℂ]
  have eq := hom_finrank_map_eq_sum_simples ℂ (tensorRight (e (label k)).rep)
    (e (label l)).rep ((e (label i)).rep ⊗ (e (label j)).rep)
  rw [← e.sum_comp] at eq
  refine eq.trans (Finset.sum_congr rfl fun v _ => ?_)
  exact congrArg₂ Nat.mul (cols _ _ _) (cols _ _ _)

include fusion in
def rows : Family (regular e unit D.R) :=
  family D.E (fun c => by
    change fusionFPDim ℂ (e (generator c)).rep = _
    rw [hecke_dimensions ℂ e unit fusion,
      (show ∀ a, (word (generator a)).length = 1 by decide) c,pow_one])
    (by change fusionFPDim ℂ (e 18).rep = _; rw [hecke_dimensions ℂ e unit fusion];rfl)
    (by change fusionFPDim ℂ (e 21).rep = _; rw [hecke_dimensions ℂ e unit fusion];rfl)

local notation "F" => rows e unit fusion D
local notation "M" => regular e unit D.R

theorem unit_left (i : Slot) :
    (F).vertex 0 i i .tip = (λ_ (obj M i)).hom := by
  change (Rows.empty M).proj (label i) (label i) .tip = _
  simp [Rows.empty,lam,regular,obj]

theorem unit_right (i : Slot) :
    (F).vertex i 0 i (root i) = (ρ_ (obj M i)).hom := by
  change (F i).proj 0 (label i) (root i) = _
  rw [(F i).last]
  simp [rho,regular,obj]

end CatLib.MoritaClassification.RankTen.Path
