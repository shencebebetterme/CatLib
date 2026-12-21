/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:43:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Convolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Recovering the antipode from the inverse fusion operator

Lemma 5.1(a). The inverse is left colinear. Restrict it along the unit
in the second factor and extract the coefficient with the counit in the
first. The resulting endomorphism is a convolution inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace Galois

def regular (H : C) [MonObj H] : Action H H :=
  ⟨μ[H],MonObj.one_mul H,(MonObj.mul_assoc H).symm⟩

def coregular (H : C) [ComonObj H] : Coaction H H :=
  ⟨Δ[H],ComonObj.comul_counit H,(ComonObj.comul_assoc H).symm⟩

def insert (H : C) [MonObj H] : H ⟶ H ⊗ H := (ρ_ H).inv ≫ H ◁ η[H]
def read (H : C) [ComonObj H] : H ⊗ H ⟶ H := ε[H] ▷ H ≫ (λ_ H).hom

variable [MonObj H] [ComonObj H]

def fusion (H : C) [MonObj H] [ComonObj H] : H ⊗ H ⟶ H ⊗ H :=
  Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ[H]

theorem op_id : op (coregular H) (regular H) (𝟙 H) = fusion H := by
  simp only [op,act,id_whiskerRight,id_comp]
  rfl

theorem insert_op (f : H ⟶ H) :
    insert H ≫ op (coregular H) (regular H) f = Δ[H] ≫ H ◁ f := by
  have w : H ◁ η[H] ≫ f ▷ H ≫ μ[H] = f ▷ (𝟙_ C) ≫ (ρ_ H).hom := by
    rw [whisker_exchange_assoc,MonObj.mul_one]
  change ((ρ_ H).inv ≫ H ◁ η[H]) ≫ Δ[H] ▷ H ≫ (α_ H H H).hom ≫
    H ◁ (f ▷ H ≫ μ[H]) = _
  rw [assoc,whisker_exchange_assoc,associator_naturality_right_assoc,
    ← whiskerLeft_comp,w,whiskerLeft_comp]
  monoidal

omit [MonObj H] in
theorem read_coeff (f : H ⟶ H) : (Δ[H] ≫ H ◁ f) ≫ read H = f := by
  rw [read,assoc,← assoc (H ◁ f),← MonoidalCategory.tensorHom_def',← assoc,
    ComonObj.counit_comul_hom,assoc,Iso.inv_hom_id,comp_id]

theorem colinear :
    fusion H ≫ Δ[H] ▷ H ≫ (α_ H H H).hom =
      Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ fusion H := by
  unfold fusion
  rw [assoc,assoc,whisker_exchange_assoc,← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc]
  have h : Δ[H] ≫ Δ[H] ▷ H = Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv := by
    rw [← assoc,ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id]
  rw [h]
  monoidal

variable [IsIso (fusion H)]

def solution (H : C) [MonObj H] [ComonObj H] [IsIso (fusion H)] : H ⟶ H ⊗ H :=
  insert H ≫ inv (fusion H)

def antipode (H : C) [MonObj H] [ComonObj H] [IsIso (fusion H)] : H ⟶ H :=
  solution H ≫ read H

theorem solution_colinear :
    solution H ≫ Δ[H] ▷ H ≫ (α_ H H H).hom = Δ[H] ≫ H ◁ solution H := by
  apply (cancel_mono (H ◁ fusion H)).mp
  rw [assoc,assoc,← colinear,solution,assoc,IsIso.inv_hom_id_assoc,
    assoc,← whiskerLeft_comp,assoc,IsIso.inv_hom_id,comp_id]
  unfold insert
  rw [assoc,whisker_exchange_assoc]
  monoidal

theorem solution_eq : solution H = Δ[H] ≫ H ◁ antipode H := by
  rw [antipode,whiskerLeft_comp,← assoc,← solution_colinear,assoc,read,
    whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,ComonObj.comul_counit]
  monoidal

omit [IsIso (fusion H)] in
theorem detect (f g : H ⟶ H)
    (h : insert H ≫ op (coregular H) (regular H) f =
      insert H ≫ op (coregular H) (regular H) g) : f = g := by
  rw [insert_op,insert_op] at h
  exact (read_coeff f).symm.trans ((congrArg (· ≫ read H) h).trans (read_coeff g))

theorem right : Δ[H] ≫ H ◁ antipode H ≫ μ[H] = ε[H] ≫ η[H] := by
  apply detect
  rw [← id_tensorHom,← op_mul,op_unit,op_id,← assoc,insert_op,← solution_eq,
    solution,assoc,IsIso.inv_hom_id]

theorem inverse : inv (fusion H) = op (coregular H) (regular H) (antipode H) := by
  apply (cancel_mono (fusion H)).mp
  rw [IsIso.inv_hom_id,← op_id,op_mul,id_tensorHom,right,op_unit]

theorem left : Δ[H] ≫ antipode H ▷ H ≫ μ[H] = ε[H] ≫ η[H] := by
  apply detect
  rw [← tensorHom_id,← op_mul,op_unit,op_id,← inverse,IsIso.hom_inv_id]

omit [IsIso (fusion H)] in
/-- Lemma 5.1(a) does not need compatibility of the multiplication
and comultiplication. -/
theorem fusion_iff : IsIso (fusion H) ↔ ∃ S : H ⟶ H,
    Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H] ∧ Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H] := by
  refine ⟨fun h => ⟨antipode H,left,right⟩,?_⟩
  rintro ⟨S,l,r⟩
  rw [← op_id]
  exact op_iso _ _ S l r

end Galois
end CatLib.Bimonad
