/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.CentralizerModular.Properties

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.MugerPrime
public import CatLib.Modular.Data.PrimeData

@[expose] public section

/-! # Prime subcategories and principal blocks of the S-matrix -/

noncomputable section
namespace CatLib

open CategoryTheory

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a finite fusion system, closure under multiplication already
forces closure under duals. -/
def ClosedSimpleClasses.ofMultiplication (K : Finset (SimpleClass C))
    (one : fusionUnitClass k ∈ K)
    (mul : ∀ i j l, i ∈ K → j ∈ K → categoryRule k C i j l ≠ 0 → l ∈ K) :
    ClosedSimpleClasses k C where
  mem i := i ∈ K
  unit := one
  dual i hi := FusionClosure.dual_mem (D := {a : SimpleClass C | a ∈ K})
    (categoryFusionSystem (C := C) k) mul (x := i) hi
  mul := mul

set_option backward.isDefEq.respectTransparency false

/-- The determinant of the principal block tests modularity of the restricted ribbon. -/
theorem ClosedSimpleClasses.pullback_isModular_iff_det (S : ClosedSimpleClasses k C)
    (r : RibbonStructure C) (K : Finset (SimpleClass C))
    (hK : ∀ a, a ∈ K ↔ S.mem a) :
    (r.pullback S.property.ι).IsModular k ↔
      IsUnit (Matrix.of fun a b : K => r.sMatrix k a b).det := by
  rw [← S.restrictRibbon_eq_pullback r, ← S.isModularSubcategory_iff r]
  exact TensorCategory.isModularSubcategory_iff_isUnit_det k r.θ S.property
    (fun _ => S.rightDual_mem) (r.premodular k) K
    (fun a => (hK a).trans (S.simple_rep a).symm)

/-- Primality is equivalent to the determinant condition on all fusion-closed
sets of simple labels, together with modularity of the ambient category. -/
theorem RibbonStructure.isPrimeModular_iff (r : RibbonStructure C) :
    r.IsPrimeModular k ↔ r.IsModular k ∧
      ModularData.IsPrimeData (categoryRule k C) (fusionUnitClass k) (r.sMatrix k) := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun K one mul det => ?_⟩
    let S := ClosedSimpleClasses.ofMultiplication K one mul
    rcases h.2 S ((S.pullback_isModular_iff_det r K (fun _ => by rfl)).mpr det) with e | e
    · left
      intro i hi
      change S.mem i at hi
      rw [e] at hi
      exact hi
    · right
      intro i
      change S.mem i
      rw [e]
      exact True.intro
  · rintro ⟨hm,h⟩
    refine ⟨hm, fun S hS => ?_⟩
    let K := Finset.univ.filter S.mem
    have hK (i) : i ∈ K ↔ S.mem i := by simp [K]
    rcases h K ((hK _).mpr S.unit)
        (fun i j l hi hj n => (hK l).mpr (S.mul i j l ((hK i).mp hi) ((hK j).mp hj) n))
        ((S.pullback_isModular_iff_det r K hK).mp hS) with e | e
    · left
      apply SetLike.ext
      intro i
      change S.mem i ↔ i = fusionUnitClass k
      exact ⟨fun hi => e i ((hK i).mpr hi), fun hi => hi.symm ▸ S.unit⟩
    · right
      exact top_unique fun i _ => (hK i).mp (e i)

end CatLib
