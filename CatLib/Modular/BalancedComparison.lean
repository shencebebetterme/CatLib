/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:16:33 +08:00
-/
module

public import CatLib.Modular.BalancedEntries
public import CatLib.Modular.DataEquiv
public import CatLib.Modular.RibbonIndicator

/-! # Comparing numbered fusion rules by dimensions and twists

On one fusion table the two scalar vectors determine the full
Hopf-link matrix by balancing. This comparison applies before
nondegeneracy has been checked.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {N : FusionTable n}
    {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]
    (p : Fin n ≃ SimpleClass C) (hp : categoryTable ℂ p = N)
    (q : Fin n ≃ SimpleClass D) (hq : categoryTable ℂ q = N)
    (r : RibbonStructure C) (s : RibbonStructure D)

include hp in
theorem numbered_dimension_mul (i j : Fin n) :
    ribbonSimpleDimension r (p i) * ribbonSimpleDimension r (p j) =
      ∑ m, (N i j m : ℂ) * ribbonSimpleDimension r (p m) := by
  let := Fintype.ofEquiv _ p
  rw [ribbonSimpleDimension_mul_over,← Equiv.sum_comp p,← hp]
  rfl

/-- The same identification of labels also identifies both modular matrices. -/
def ModularDataEquiv.ofNumberedVectors {a : Fin n}
    (pu : p a = fusionUnitClass ℂ) (qu : q a = fusionUnitClass ℂ)
    (d : ∀ i, ribbonSimpleDimension r (p i) = ribbonSimpleDimension s (q i))
    (t : ∀ i, twistScalar ℂ r (p i) = twistScalar ℂ s (q i)) :
    ModularDataEquiv ℂ r s where
  labels := p.symm.trans q
  unit := by rw [← pu,Equiv.trans_apply,Equiv.symm_apply_apply,qu]
  twist i := by
    obtain ⟨i,rfl⟩ := p.surjective i
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,t]
  entry i j := by
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨j,rfl⟩ := p.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    apply mul_left_cancel₀ (show twistScalar ℂ r (p i) * twistScalar ℂ r (p j) ≠ 0 from
      mul_ne_zero (Vafa.twistUnit ℂ r _).ne_zero (Vafa.twistUnit ℂ r _).ne_zero)
    rw [ModularDatum.numbered_balance r p hp,t i,t j,ModularDatum.numbered_balance s q hq]
    exact Finset.sum_congr rfl fun k _ => by rw [t,d]

end CatLib
