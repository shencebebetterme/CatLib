/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:39:31 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Vector
public import CatLib.Models.WZW.OddOrthogonal.Signature

/-! # The Witt square of the type B model belongs to the Ising cycle -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open CategoryTheory MonoidalCategory DynkinType FusionCenter Fermionic
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "M" => quantumModel (T) (K)
local notation "WC" => W (T) (K)
local notation "P" => RibbonCategory.ribbon (C:=WC)
local notation "S" => ClosedSimpleClasses.centralizer (LinePair.classes (odd_line hn))

/-- The Ising-cycle part of (6.23), by an equivalence of fermion centralizers. -/
theorem in_ising_cycle :
    ∃ i : Fin 16, 2 • quantumClass (T) (K) = i.val • Witt.classOf Ising.model := by
  let := SimpleClass.fintype ℂ (WC)
  have hr := quantumModel_positive (T) (K)
  obtain ⟨b,h⟩ := (odd_line hn).extension (M).nondegenerate hr (line_spin hn) (neutral_self hn)
  let := BraidedFusionCategory.ofExisting ℂ (S).Category
  let B : SuperWitt.Model ℂ := { C := (S).Category, base := b }
  exact OrthogonalDiagram.double (B:=B) (X:=Witt.ofCategory ℂ (WC) (M).nondegenerate) h
    (restricted_positive (S) hr) (tensor_vector hn)

end CatLib.WZW.TypeB
