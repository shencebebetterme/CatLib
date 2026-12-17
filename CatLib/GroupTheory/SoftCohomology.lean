/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:55:43 +08:00
-/
module

public import CatLib.GroupTheory.ThirdAlternation

/-! # The soft subgroup of third cohomology -/

@[expose] public section
noncomputable section
namespace CatLib
open groupCohomology CategoryTheory
universe u
variable {G A : Type u} [CommGroup G] [CommGroup A] {ω η : G → G → G → A}

namespace IsAssociatorCocycle
variable (h : IsAssociatorCocycle ω) (g : IsAssociatorCocycle η)
include h g

theorem mul : IsAssociatorCocycle (ω * η) := by
  intro a b c d
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,h,g]
  ac_rfl

theorem cohomologyClass_mul_pair :
    (h.mul g).cohomologyClass = h.cohomologyClass + g.cohomologyClass := by
  unfold cohomologyClass
  rw [← map_add]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G A) 3)).mp inferInstance
  rw [iCocycles_mk,map_add,iCocycles_mk,iCocycles_mk]
  rfl

omit h g in
theorem alt_mul_apply (x y z : G) : alt₃ (ω * η) x y z = alt₃ ω x y z * alt₃ η x y z := by
  apply Additive.ofMul.injective
  simp only [alt₃_formula,Pi.mul_apply,ofMul_mul,ofMul_div]
  abel

theorem alternating_mul : (h.mul g).alternating = h.alternating * g.alternating :=
  Subtype.ext (MonoidHom.ext fun x => MonoidHom.ext fun y => MonoidHom.ext fun z =>
    alt_mul_apply x y z)

end IsAssociatorCocycle

abbrev ScalarH3 (G A : Type u) [Group G] [CommGroup A] :=
  Multiplicative (groupCohomology (trivialAssociatorCoefficients G A) 3)

namespace ScalarH3
open Multiplicative

def value (c : ScalarH3 G A) : alternatingForms G A :=
  (exists_associatorCocycle_of_class c.toAdd).choose_spec.choose.alternating

private theorem value_class (h : IsAssociatorCocycle ω) :
    value (ofAdd h.cohomologyClass) = h.alternating :=
  IsAssociatorCocycle.alternating_congr _ h
    (exists_associatorCocycle_of_class h.cohomologyClass).choose_spec.choose_spec

variable (G A) in
/-- The alternation homomorphism on Mathlib group cohomology. -/
def alternation : ScalarH3 G A →* alternatingForms G A :=
  MonoidHom.mk' value (by
    intro c d
    obtain ⟨ω,h,p⟩ := exists_associatorCocycle_of_class c.toAdd
    obtain ⟨η,g,q⟩ := exists_associatorCocycle_of_class d.toAdd
    change value (ofAdd (c.toAdd + d.toAdd)) = value (ofAdd c.toAdd) * value (ofAdd d.toAdd)
    rw [← p,← q,← h.cohomologyClass_mul_pair g,value_class,value_class,value_class,h.alternating_mul g])

theorem alternation_class (h : IsAssociatorCocycle ω) :
    alternation G A (ofAdd h.cohomologyClass) = h.alternating := value_class h

variable (G A) in
def soft := (alternation G A).ker

/-- Davydov–Simmons, Lemma 2.2.4. -/
theorem mem_soft [RootableBy A ℕ] (h : IsAssociatorCocycle ω) :
    ofAdd h.cohomologyClass ∈ soft G A ↔ IsSoft ω := by
  rw [soft,MonoidHom.mem_ker,alternation_class,h.soft_iff]
  constructor
  · intro e x y z
    exact congrArg (fun c : alternatingForms G A => c.val x y z) e
  · intro e
    exact Subtype.ext (MonoidHom.ext fun x => MonoidHom.ext fun y => MonoidHom.ext fun z => e x y z)

end ScalarH3
end CatLib
