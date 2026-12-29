/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:30:47 +08:00
-/
module

public import CatLib.Models.SlTwo.BosonAlgebra
public import CatLib.Models.SlTwo.SixPhase
public import CatLib.FusionCategory.Fermionic.Zesting.FusionRules

/-!
# Modification of the SU(2) product by the order-two boson

At positive level divisible by four the top weight is a nontrivial boson.
Its monodromy grading agrees with weight parity. Inserting this line in
the odd-odd product therefore reflects precisely one odd input.

The level-four construction realizes the ring described by S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §9.1. We construct the tensor product directly on
homogeneous objects using the order-two associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory Fermionic
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- A nontrivial grading of the Clebsch–Gordan rule by two signs is weight parity. -/
theorem parity_of_grading {k : ℕ} (pos : 0 < k) (d : Weight k → Bool)
    (mul : ∀ i j l, fusion k i j l ≠ 0 → d l = (d i ^^ d j))
    (odd : ∃ i, d i = true) (i : Weight k) : d i = decide (i.val % 2 = 1) := by
  let one : Weight k := ⟨1,by omega⟩
  have zero : d 0 = false := by
    have a := mul 0 0 0 (by simp)
    revert a
    cases d 0 <;> decide
  have formula (n : ℕ) (hn : n < k+1) :
      d ⟨n,hn⟩ = if n % 2 = 1 then d one else false := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      have lt : n < k+1 := by omega
      have edge : fusion k one ⟨n,lt⟩ ⟨n+1,hn⟩ ≠ 0 := by
        simp only [one,fusion,fusionCoeff,Nat.even_iff]
        split <;> omega
      rw [mul _ _ _ edge,ih lt]
      split_ifs <;> first | omega | simp
  obtain ⟨⟨j,hj⟩,hit⟩ := odd
  rw [formula j hj] at hit
  split at hit
  · obtain ⟨i,hi⟩ := i
    rw [formula i hi,hit]
    by_cases h : i % 2 = 1 <;> simp [h]
  · cases hit

/-- Order-two modification in the original alcove numbering. -/
def modifiedTable (k : ℕ) : FusionTable (k+1) := fun i j l =>
  if decide (i.val % 2 = 1) && decide (j.val % 2 = 1) then fusion k i.rev j l
  else fusion k i j l

/-- Reflection leaves the positive dimension character unchanged. -/
theorem modifiedDimensionCharacter (k : ℕ) : (modifiedTable k).DimensionCharacter (qdim k) where
  positive := qdim_pos k
  map_mul i j := by
    by_cases h : (decide (i.val % 2 = 1) && decide (j.val % 2 = 1)) = true
    · simpa only [modifiedTable,ite_eq_left h,table,SU2.qdim_rev] using
        (dimensionCharacter k).map_mul i.rev j
    · simpa only [modifiedTable,ite_eq_right h,table] using (dimensionCharacter k).map_mul i j

theorem modifiedGlobalFPDim (k : ℕ) : (modifiedTable k).globalFPDim = (table k).globalFPDim :=
  (modifiedDimensionCharacter k).globalFPDim_eq.trans (dimensionCharacter k).globalFPDim_eq.symm

namespace SU2.Boson
variable {N : ℕ} (hn : 0 < N)

include hn in
theorem isBoson : Zest.IsBoson (J N).rep :=
  ⟨square N,ne_unit N hn,self N⟩

theorem nondegenerate (N : ℕ) : IsMugerNondegenerate (SU2 (4*N)) :=
  (data (4*N)).ribbon.isMugerNondegenerate_of_isModular ℂ (data (4*N)).modular

/-- The modified category includes the finite sums of homogeneous objects. -/
abbrev Modified := Zest.Total (isBoson hn) (nondegenerate N)

def modifiedLabels : Weight (4*N) ≃ SimpleClass (Modified hn) :=
  (labels (4*N)).trans (Zest.labels (isBoson hn) (nondegenerate N))

theorem odd_label (i : Weight (4*N)) :
    (Zest.label (isBoson hn) (labels (4*N) i)).odd = decide (i.val % 2 = 1) := by
  refine parity_of_grading (by omega : 0 < 4*N)
    (fun a => (Zest.label (isBoson hn) (labels (4*N) a)).odd) ?_ ?_ i
  · intro a b c e
    exact Zest.label_odd_mul (isBoson hn) _ _ _ (by rwa [label_multiplicity])
  · obtain ⟨x,hx⟩ := Zest.exists_odd_label (isBoson hn) (nondegenerate N)
    obtain ⟨i,rfl⟩ := (labels (4*N)).surjective x
    exact ⟨i,hx⟩

theorem table_modified : categoryTable ℂ (modifiedLabels hn) = modifiedTable (4*N) := by
  funext i j l
  have e : fusionMultiplicity ℂ (J N).rep (labels (4*N) i).rep (labels (4*N) i.rev).rep ≠ 0 := by
    rw [J,label_multiplicity]
    simp only [fusion,fusionCoeff,boson_val,Fin.val_rev,Nat.even_iff]
    split <;> omega
  have a := Zest.label_fusion_of_line (isBoson hn) (nondegenerate N) _ _ (labels (4*N) j)
    (labels (4*N) l) e
  rw [odd_label hn,odd_label hn,label_multiplicity,label_multiplicity] at a
  exact a

end SU2.Boson
end CatLib.SlTwo
