/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:38:40 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Fourier

/-! # Conjugacy classes and the character table of a pivotal fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)

/-- A conjugacy class is a simple constituent of the induced unit. -/
abbrev Conjugacy (I : C ⥤ Center C) :=
  {i : SimpleClass (Center C) // ∃ f : i.rep ⟶ I.obj (𝟙_ C), f ≠ 0}

variable (r : Conjugacy k I)

def inclusion : r.val.rep ⟶ (U) := r.property.choose

omit [IsAlgClosed k] in
theorem inclusion_ne : inclusion k r ≠ 0 := r.property.choose_spec

def size := pivotalDimension k p r.val.rep.1

include n in
theorem size_ne : size k p r ≠ 0 := by
  let := fusion_of_dimension_ne_zero k _ n
  rw [size,← pivotalDimension_centerPivotal]
  exact simple_quantumDimension_ne_zero k (X := r.val.rep) ((centerPivotal p).iso.app r.val.rep)

def retraction : (U) ⟶ r.val.rep := by
  let := fusion_of_dimension_ne_zero k _ n
  exact ((IsMultifusionCategory.semisimple (k := k) (U)).simple_map_retract (inclusion_ne k r)).choose

theorem split : inclusion k r ≫ retraction k p n r = 𝟙 _ := by
  let := fusion_of_dimension_ne_zero k _ n
  exact ((IsMultifusionCategory.semisimple (k := k) (U)).simple_map_retract (inclusion_ne k r)).choose_spec

def block : End (U) := End.of (retraction k p n r ≫ inclusion k r)

/-- The idempotent in the Grothendieck algebra corresponding to the class. -/
def component : (R) := (equivalence k a p).symm (block k p n r)

def indicator : (A) ⟶ 𝟙_ C := functions k a p (component k a p n r)

theorem indicator_eq : indicator k a p n r = classFunctionEquiv k a (block k p n r) := by
  simp [indicator,functions,component]

variable [Fintype (SimpleClass C)]

def classSum : 𝟙_ C ⟶ (A) := (fourier k a p n).symm (indicator k a p n r)

def average : 𝟙_ C ⟶ (A) := (size k p r)⁻¹ • classSum k a p n r

/-- Definition 6.8. -/
def entry (i : SimpleClass C) := pairing k (average k a p n r) (internalCharacter k a p i.rep)

theorem entry_eq (i : SimpleClass C) :
    entry k a p n r i = (size k p r)⁻¹ * (G) * (B).repr (component k a p n r) ((D) i) := by
  rw [entry,average,pairing,Linear.smul_comp,map_smul,smul_eq_mul]
  change _ * pairing k (elements k a p (inverseValues k a p (indicator k a p n r))) _ = _
  rw [elements_pair,inverseValues,indicator,LinearEquiv.symm_apply_apply]
  change _ * (_ * _ * d k p i) = _
  rw [mul_right_comm,div_mul_cancel₀ _ (show d k p i ≠ 0 from dim_ne k p i),mul_assoc]

theorem coeff_eq (i : SimpleClass C) :
    (B).repr (component k a p n r) i = size k p r / (G) * entry k a p n r ((D) i) := by
  rw [entry_eq,dual_dual,← mul_assoc,div_eq_mul_inv]
  have s := size_ne k p n r
  field_simp

/-- Shimizu 6.9. The pivotal dimensions cancel with the corrected inverse in (6.10). -/
theorem expansion :
    indicator k a p n r = (size k p r / (G)) • ∑ i : SimpleClass C,
      entry k a p n r ((D) i) • internalCharacter k a p i.rep := by
  rw [indicator,← (B).sum_repr (component k a p n r),map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,functions_basis,coeff_eq,smul_smul]

end CatLib.FusionCenter.CharacterTable
