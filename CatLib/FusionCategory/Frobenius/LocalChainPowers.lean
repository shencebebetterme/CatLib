/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:25:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalChainTransport

/-! # Simple objects of a singly generated fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Subquotients of nonnegative powers form a tensor-closed set
of simple labels. Closure under duality follows by FP balance. -/
def powers (X : C) : ClosedSimpleClasses ℂ C := by
  refine ClosedSimpleClasses.ofTensorClosed ℂ
    (fun i => ∃ n, Nonempty (Retract i.rep (tensorPowerObject X n))) ?_ ?_
  · exact ⟨0,⟨Retract.ofIso (fusionUnitClassRepIso ℂ)⟩⟩
  · rintro i j l ⟨n,⟨a⟩⟩ ⟨m,⟨b⟩⟩ h
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero
      (show Module.finrank ℂ (l.rep ⟶ i.rep ⊗ j.rep) ≠ 0 from h))
    let := mono_of_nonzero_from_simple hf
    exact ⟨m+n,⟨(retractMono f).trans ((retractTensor a b).trans
      (Retract.ofIso (tensorPowerConcat X n m)))⟩⟩

theorem mem_powers (X : C) : (powers X).property X := by
  rintro i ⟨f,hf⟩
  let := mono_of_nonzero_from_simple hf
  exact ⟨1,⟨(retractMono f).trans (Retract.ofIso (ρ_ X).symm)⟩⟩

/-- In particular, a simple of ⟨X⟩ occurs in a nonnegative power of X. -/
theorem exists_power {X Y : C} [Simple Y] (h : generated X Y) :
    ∃ n, Nonempty (Retract Y (tensorPowerObject X n)) := by
  let := SimpleClass.fintype ℂ C
  have hm := generated_le (powers X).isTensor (mem_powers X) Y h
  have hy : (powers X).mem (SimpleClass.of Y) :=
    hm _ ⟨(SimpleClass.repOfIso Y).hom,fun e =>
      id_nonzero Y (by simpa [e] using (SimpleClass.repOfIso Y).inv_hom_id.symm)⟩
  obtain ⟨n,⟨i⟩⟩ := hy
  exact ⟨n,⟨(Retract.ofIso (SimpleClass.repOfIso Y).symm).trans i⟩⟩

theorem power_mem {X : C} {P : ObjectProperty C} (hp : IsTensorSubcategory P)
    (hx : P X) (n : ℕ) : P (tensorPowerObject X n) := by
  induction n with
  | zero => exact hp.unit
  | succ n ih => exact hp.tensor hx ih

theorem generated_simple_iff {X Y : C} [Simple Y] :
    generated X Y ↔ ∃ n, Nonempty (Retract Y (tensorPowerObject X n)) := by
  refine ⟨exists_power,?_⟩
  rintro ⟨n,⟨e⟩⟩
  exact of_retract (generated_tensor X) e (power_mem (generated_tensor X) (mem_generated X) n)

open FusionCenter

attribute [local instance 2000] RightRigidCategory.rightDual

def unitConjugate (U : C) : ((𝟙_ C) ⊗ U ⊗ (𝟙_ C)ᘁ) ≅ U :=
  λ_ _ ≪≫ whiskerLeftIso U unitRightDual ≪≫ ρ_ _

theorem preimage_powers {P : ObjectProperty C} (hp : IsTensorSubcategory P)
    {X : C} (h : P ≤ preimage X P) (k : ℕ) :
    P ≤ preimage (tensorPowerObject X k) P := by
  induction k with
  | zero => exact fun U hu => hp.of_iso (unitConjugate U).symm hu
  | succ k ih =>
    intro U hu
    exact hp.of_iso (conjugateProduct X (tensorPowerObject X k) U).symm
      (h _ (ih _ hu))

/-- Starting from the unit, closure under conjugation generates every
square Y Y* with Y simple in ⟨X⟩. -/
theorem adjoint_le {P : ObjectProperty C} (hp : IsTensorSubcategory P)
    {X : C} (h : P ≤ preimage X P) : adjointSubcategory (generated X) ≤ P := by
  intro V hv
  refine hv P hp (hp.serre ℂ) ?_
  rintro _ ⟨Y,hy,simple,⟨e⟩⟩
  obtain ⟨n,⟨i⟩⟩ := exists_power hy
  let T := tensorPowerObject X n
  have ht : P (T ⊗ Tᘁ) := hp.of_iso (whiskerLeftIso T (λ_ (Tᘁ : C)))
    (preimage_powers hp h n _ hp.unit)
  exact hp.of_iso e.symm (of_retract hp (retractTensor i (retractDual i)) ht)

end CatLib.Frobenius.LocalChain
