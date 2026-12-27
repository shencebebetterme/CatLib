/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TwoCategory.Sums.OfResolution
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Binary and finite direct sums

It suffices to supply an object with zero identity and binary sums.
Inductively combine the product cones, then recover both universal
properties from the projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [LocallyAdditive B] [∀ X Y : B, HasFiniteBiproducts (X ⟶ Y)]

/-- A binary resolution of the identity gives a direct sum indexed by `Fin 2`. -/
def DirectSum.binary {X Y P : B} (p : P ⟶ X) (q : P ⟶ Y) (i : X ⟶ P) (j : Y ⟶ P)
    (ip : i ≫ p ≅ 𝟙 X) (jq : j ≫ q ≅ 𝟙 Y)
    (iq : IsZero (i ≫ q)) (jp : IsZero (j ≫ p))
    (s : 𝟙 P ⟶ p ≫ i) (t : 𝟙 P ⟶ q ≫ j) (r : p ≫ i ⟶ 𝟙 P) (u : q ≫ j ⟶ 𝟙 P)
    (total : s ≫ r + t ≫ u = 𝟙 (𝟙 P)) : DirectSum ![X, Y] P := by
  let π : ∀ k, P ⟶ ![X, Y] k := Fin.cases p (Fin.cases q fun i => i.elim0)
  let ι : ∀ k, ![X, Y] k ⟶ P := Fin.cases i (Fin.cases j fun i => i.elim0)
  let a : ∀ k, 𝟙 P ⟶ π k ≫ ι k := Fin.cases s (Fin.cases t fun i => i.elim0)
  let b : ∀ k, π k ≫ ι k ⟶ 𝟙 P := Fin.cases r (Fin.cases u fun i => i.elim0)
  refine DirectSum.ofResolution π ι ?_ ?_ a b ?_
  · intro k
    exact Fin.cases ip (Fin.cases jq fun i => i.elim0) k
  · intro k l h
    fin_cases k <;> fin_cases l
    · exact (h rfl).elim
    · exact iq
    · exact jp
    · exact (h rfl).elim
  · rw [Fin.sum_univ_two]
    exact total

/-- A zero object and binary products suffice for all finite direct sums. -/
theorem HasFiniteSums.of_zero_binary (zero : ∃ Z : B, IsZero (𝟙 Z))
    (binary : ∀ X Y : B, ∃ P, Nonempty (ProductCone ![X, Y] P)) :
    HasFiniteSums B := by
  intro n
  induction n with
  | zero =>
    intro x
    obtain ⟨Z, hZ⟩ := zero
    refine ⟨Z, ⟨DirectSum.ofResolution (D := x) (P := Z) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (hZ.eq_of_src _ _)⟩⟩
  | succ n ih =>
    intro x
    obtain ⟨Q, ⟨S⟩⟩ := ih (fun i => x i.succ)
    obtain ⟨P, ⟨T⟩⟩ := binary (x 0) Q
    let π : ∀ i, P ⟶ x i := Fin.cases (T.π 0) (fun i => T.π 1 ≫ S.π i)
    refine ⟨P, ⟨DirectSum.ofProjections π ?_ ?_⟩⟩
    · intro Z f
      let tail := S.toProductCone.lift (fun i => f i.succ)
      let g : ∀ j, Z ⟶ ![x 0, Q] j := Fin.cases (f 0) (Fin.cases tail fun i => i.elim0)
      refine ⟨T.lift g, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact ⟨T.liftπ g 0⟩
      | succ i =>
        exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (T.liftπ g 1) (S.π i) ≪≫
          S.toProductCone.liftπ (fun i => f i.succ) i⟩
    · intro a b e
      refine ⟨T.isoMk fun i => ?_⟩
      refine Fin.cases (e 0) (Fin.cases ?_ (fun j => j.elim0)) i
      exact S.toProductCone.isoMk (f := a ≫ T.π 1) (g := b ≫ T.π 1)
        fun i => α_ _ _ _ ≪≫ e i.succ ≪≫ (α_ _ _ _).symm

end CatLib.TwoCategory
