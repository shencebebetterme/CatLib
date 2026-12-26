/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:00:11 +08:00
-/
module

public import CatLib.Modular.Invariant.Basic
public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.GaloisParity

/-! # Physical invariants on ribbon categories and modular data -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Matrix
set_option backward.isDefEq.respectTransparency false
variable {I k : Type*} [Field k] [Fintype I]

/-- An invariant for a modular datum, with its own choice of twist convention. -/
def ModularDatum.IsInvariant [DecidableEq I] (d : ModularDatum k I) (Z : Matrix I I k) : Prop :=
  IsModularInvariant d.vacuum d.S (fun i => d.T i) Z

section Ribbon
open FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C

/-- The vacuum and both matrices are taken directly from the ribbon category. -/
def RibbonStructure.IsInvariant (Z : Matrix L L k) : Prop :=
  IsModularInvariant (fusionUnitClass k) (r.sMatrix k) (twistScalar k r) Z

variable [CharZero k] (hm : r.IsModular k)

/-- CatLib's modular datum uses inverse twists, which give the same invariants. -/
theorem FusionCenter.modularDatumOfRibbon_invariant_iff (Z : Matrix L L k) :
    (modularDatumOfRibbon k r hm).IsInvariant Z ↔ r.IsInvariant k Z :=
  IsModularInvariant.inv_iff (t := twistScalar k r)

include hm in
/-- Galois parity and simultaneous permutation of all multiplicities, for
every invariant of a modular ribbon category. -/
theorem FusionCenter.ribbon_invariant_parity {δ : k}
    (hδ : δ ^ 2 = ∑ a, ribbonSimpleDimensionOver k r a ^ 2) (σ : k ≃+* k) :
    ∃ π : Equiv.Perm L, ∃ ε : L → k, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      (∀ a i, σ (r.sMatrix k i a / δ) = ε a * (r.sMatrix k i (π a) / δ)) ∧
      ∀ Z : Matrix L L k, r.IsInvariant k Z → ∀ i j,
        Z i j = Z (π i) (π j) ∧ (Z i j ≠ 0 → ε i = ε j) := by
  obtain ⟨π,ε,sign,move,p⟩ := ribbon_galois_parity k r hm hδ σ
  refine ⟨π,ε,sign,move,fun Z h i j => ?_⟩
  choose n hn using (show IsModularInvariant _ _ _ Z from h).multiplicity
  let N : Matrix L L ℕ := Matrix.of n
  have e : N.map (Nat.cast : ℕ → k) = Z := Matrix.ext fun a b => (hn a b).symm
  obtain ⟨q,s⟩ := p N (by rw [e]; exact h.commute) i j
  rw [← e, Matrix.map_apply, Matrix.map_apply]
  exact ⟨congrArg Nat.cast q,fun ne => s fun z => ne (by rw [z,Nat.cast_zero])⟩

end Ribbon
end CatLib
