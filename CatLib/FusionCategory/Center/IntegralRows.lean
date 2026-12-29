/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.WeakTransfer
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Central rows from integral characters of a numbered fusion table

An integral character of squared norm `f` gives a twist-one central label.
The entries of its normalized modular row are restriction multiplicities
paired with the character, divided by `f`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing InducedUnit CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)

/-- Record the central row, its vacuum entry, and the FP dimension of the
underlying object. The category need not be braided. -/
theorem exists_integral_row (p : PivotalStructure C) (hs : p.IsSpherical)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) {n : ℕ}
    (e : Fin n ≃ SimpleClass C) (z : Fin n → ℤ)
    (hn : z (e.symm (fusionUnitClass ℂ)) ≠ 0)
    (hm : ∀ i j, z i * z j = ∑ k, (categoryTable ℂ e i j k : ℤ) * z k)
    {f : ℕ} (hf : ∑ i, z i ^ 2 = (f : ℤ)) (pos : 0 < f) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let S := centerNormalizedS p r
    ∃ b : L, vacuum b = 1 ∧ twistScalar ℂ r b = 1 ∧
      S (fusionUnitClass ℂ) b = 1 / (f : ℂ) ∧
      fusionFPDim ℂ b.rep.1 = fusionGlobalFPDim (C := C) ℂ / f ∧
      ∀ j : L, S b j = (↑(∑ i, (coeff j (e i) : ℤ) * z i) : ℂ) / f := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht := centerBraidingTwist_induced p
  obtain ⟨χ,val⟩ := ModularDimension.character_of_table e (fun i => (z i : ℂ))
    (by exact_mod_cast hn) (fun i j => by exact_mod_cast hm i j)
  obtain ⟨b,line⟩ := line_of_character p hs χ
  have row := line.row r ht
  have norm : χ averageUnit = (f : ℂ) := by
    rw [character_average,← e.sum_comp]
    simp only [val,map_intCast,← sq]
    exact_mod_cast hf
  have degree : dualCodegree χ = (f : ℂ) := by
    rw [← norm,character_average,dualCodegree]
    simp only [character_dual_eq_conjugate]
  have vac := row_vacuum p hs r ht χ b row
  rw [line.one,Nat.cast_one,norm] at vac
  have entry := (eq_div_iff (Nat.cast_ne_zero.mpr pos.ne')).mpr vac
  refine ⟨b,line.one,?_,entry,?_,?_⟩
  · simpa only [line.one,Nat.cast_one,mul_one] using twist_fixed p r ht b
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_div,Complex.ofReal_natCast,← degree]
    exact (line.weak_dimension hs weak).2
  · intro j
    rw [← row_value p r χ b row j,entry,of_eq_sum_simples ℂ,← e.sum_comp,map_sum]
    simp only [map_mul,map_natCast,zsmul_eq_mul,val,Int.cast_sum,Int.cast_mul,Int.cast_natCast,coeff]
    ring

end CatLib.FusionCenter.Restriction
