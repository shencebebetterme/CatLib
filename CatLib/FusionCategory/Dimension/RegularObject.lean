/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:13:10 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.Gap

/-! # Realizing regular Hom weights by objects

For `F : C ⥤ B`, put one copy of each `Xᵢ` in `W(Y)` for each basis
element of `Hom(F Xᵢ,Y)`. Then `FPdim(W(Y))` is the regular Hom weight.
If the unit occurs and the weight is not one, the weight is at least two.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {B : Type*} [Category* B] [Preadditive B] [Linear k B]
  (F : C ⥤ B) (Y : B)

/-- A summand of the regular Hom object is labelled by `(i,j)` with
`j < dim Hom(F Xᵢ,Y)`. -/
abbrev regularHomLabels := Σ i : SimpleClass C, Fin (Module.finrank k (F.obj i.rep ⟶ Y))

/-- The underlying direct sum `W(Y) = ⨁ᵢ Xᵢ^⊕dim Hom(F Xᵢ,Y)`. -/
def regularHomObject : C := ⨁ fun i : regularHomLabels k F Y => i.1.rep

theorem fpDim_regularHomObject : fusionFPDim k (regularHomObject k F Y) =
    regularHomWeight k F Y := by
  rw [regularHomObject, fusionFPDim_biproduct, Fintype.sum_sigma]
  simp [regularHomWeight, mul_comm]

/-- A nonzero map `F(𝟙) ⟶ Y` puts `𝟙` in the regular Hom object as a retract. -/
def regularHomUnitRetract [Module.Finite k (F.obj (fusionUnitClass (C := C) k).rep ⟶ Y)]
    (f : F.obj (𝟙_ C) ⟶ Y) (hf : f ≠ 0) : Retract (𝟙_ C) (regularHomObject k F Y) := by
  let e := fusionUnitClassRepIso (C := C) k
  have pos := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr
    ⟨F.map e.hom ≫ f,fun z => hf ((cancel_epi (F.map e.hom)).mp (z.trans comp_zero.symm))⟩
  let i : regularHomLabels k F Y := ⟨fusionUnitClass k,⟨0,pos⟩⟩
  let V := fun a : regularHomLabels k F Y => a.1.rep
  exact (Retract.ofIso e.symm).trans ⟨biproduct.ι V i,biproduct.π V i,biproduct.ι_π_self V i⟩

/-- If `𝟙` is a summand, there is no regular weight strictly between one and two. -/
theorem regularHomWeight_gap [Module.Finite k (F.obj (fusionUnitClass (C := C) k).rep ⟶ Y)]
    (f : F.obj (𝟙_ C) ⟶ Y) (hf : f ≠ 0) :
    regularHomWeight k F Y = 1 ∨ 2 ≤ regularHomWeight k F Y := by
  rw [← fpDim_regularHomObject]
  let p := regularHomUnitRetract k F Y f hf
  by_cases h : IsIso p.i
  · exact Or.inl ((fusionFPDim_iso k (asIso p.i).symm).trans (fusionFPDim_unit k))
  · have gap := fusionFPDim_gap_of_mono k p.i h
    rw [fusionFPDim_unit, one_add_one_eq_two] at gap
    exact Or.inr gap

end CatLib
