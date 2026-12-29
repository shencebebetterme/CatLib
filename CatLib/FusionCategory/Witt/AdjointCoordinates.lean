/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:59:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.AdjointGenerators
public import CatLib.FusionCategory.Witt.PropertySMixed
public import CatLib.FusionCategory.SuperWitt.PropertySImage

/-! # Adjoint generator counts and simultaneous coordinates

The adjoint generators of ranks two through five form sixteen independent
infinite cycles. For an arbitrary selection of odd levels, the same
coordinates work with finite support and remain independent after adjoining
the pointed and Ising classes or passing to the super-Witt group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Adjoint
open scoped Classical DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {ι : Type*} (f : ι ↪ ℕ)

theorem two_le (i : ι) : (two (f i)).subgroup ≤ subgroup f :=
  ((subgroup_le f).mp le_rfl).1 i

theorem three_le : three.subgroup ≤ subgroup f :=
  ((subgroup_le f).mp le_rfl).2

theorem disjoint :
    Disjoint (subgroup f) (pointedSubgroup ℂ ⊔ isingSubgroup ℂ) :=
  propertyS_disjoint_pointed_ising.mono_left (le_propertyS f)

def mixedCoordinates [DecidableEq ι] :
    ((⨁ _ : Index f, ℤ) × (ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+
      ↥(subgroup f ⊔ (pointedSubgroup ℂ ⊔ isingSubgroup ℂ)) :=
  ((coordinates f).prodCongr pointedIsingCoordinates).trans
    (Coordinates.combine (disjoint f))

def superCoordinates [DecidableEq ι] :
    (⨁ _ : Index f, ℤ) ≃+ (subgroup f).map (SuperWitt.baseChange ℂ) :=
  (coordinates f).trans (Coordinates.imageOfInjOn _
    _ (SuperWitt.injective_on_propertyS.mono (le_propertyS f)))

@[simp] theorem superCoordinates_of [DecidableEq ι] (i : Index f) (m : ℤ) :
    (superCoordinates f (DirectSum.of (fun _ => ℤ) i m)).val =
      m • SuperWitt.baseChange ℂ (classOf (generator f i)) := by
  change SuperWitt.baseChange ℂ (coordinates f (DirectSum.of _ i m)).val = _
  rw [coordinates_of,map_zsmul]

/-- Add the contributions φ(ℓ+2)/2 from the distinct selected levels
and three from adjoint SU(3). -/
theorem card_index [Fintype ι] :
    Nat.card (Index f) = (∑ i, (level (f i)+2).totient / 2) + 3 := by
  have : ∀ i : ι, Finite (RootPair (level (f i)+2)) :=
    fun _ => RootPair.finite (by unfold level;omega)
  have : Finite (RootPair 7) := RootPair.finite (by decide)
  rw [Index,Nat.card_sum,Nat.card_sigma,RootPair.card (by decide : 2 < 7)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
    RootPair.card (by unfold level;omega)) ?_
  decide

/-- All odd SU(2) adjoint levels at least three together with the
adjoint SU(3) rule at level four. -/
abbrev allLevels := Function.Embedding.refl ℕ

/-- Exactly those levels whose adjoint rank is two through five. -/
abbrev smallLevels : Fin 4 ↪ ℕ := Fin.valEmbedding

theorem small_rank : Nat.card (Index smallLevels) = 16 := by
  rw [card_index]
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
  decide

def smallCoordinates : (Fin 16 → ℤ) ≃+ subgroup smallLevels :=
  (integerVectors small_rank (by decide)).trans (coordinates smallLevels)

theorem small_le_all : subgroup smallLevels ≤ subgroup allLevels :=
  (subgroup_le smallLevels).mpr ⟨fun i => two_le allLevels i.val,three_le allLevels⟩

end CatLib.Witt.Adjoint
