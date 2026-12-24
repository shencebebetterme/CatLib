/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:35:22 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Strong
public import CatLib.Modular.VerlindeOver

/-! # The weights of modular characters

For a modular category the class dimension of a Hopf-link row is
the square of the corresponding simple dimension. We extract unit
multiplicities by summing characters with the class dimension weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C


theorem vacuum_sum (χ : I → K →+* ℂ) (inj : Function.Injective χ) (X : C) :
    ∑ a, classDim p hs (χ a) * χ a (of X) =
      globalDim p * (Module.finrank ℂ (𝟙_ C ⟶ X) : ℂ) := by
  let u := fusionUnitClass (C := C) ℂ
  have e : of u.rep = 1 := (of_iso (fusionUnitClassRepIso ℂ)).trans of_unit
  have h (j : I) : ∑ a, classDim p hs (χ a) * χ a (of j.rep) =
      if u = j then globalDim p else 0 := by
    simpa only [e,map_one,star_one,mul_one] using column p hs χ inj u j
  have v : Module.finrank ℂ (u.rep ⟶ X) = Module.finrank ℂ (𝟙_ C ⟶ X) :=
    (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl X)).finrank_eq
  rw [of_eq_sum_simples ℂ X]
  simp only [map_sum,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_natCast,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single u]
  · simp_rw [mul_left_comm (classDim p hs _),← Finset.mul_sum,h]
    simp only [ite_true,v,mul_comm]
  · intro j _ hj
    simp_rw [mul_left_comm (classDim p hs _),← Finset.mul_sum,h]
    simp [Ne.symm hj]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

variable [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ)

local notation "P" => r.toBraidingTwist.toPivotal
local notation "H" => hopfLinkCharacter r
include hm

theorem modular_mass (a : I) : mass (H a) = globalDim P / ribbonSimpleDimension r a ^ 2 := by
  rw [mass_eq_sum]
  simp only [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
    ← sMatrix_move_dual_over ℂ r hm,div_mul_div_comm,← Finset.sum_div,← sq]
  have e := sMatrix_orthogonality_over ℂ r hm a a
  simp only [ite_true] at e
  rw [e]
  rfl

theorem modular_classDim (a : I) :
    classDim P r.isSpherical (H a) = ribbonSimpleDimension r a ^ 2 := by
  rw [classDim_eq,modular_mass r hm,div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (globalDim_pos _ r.isSpherical).ne']

theorem modular_rows : Function.Surjective (hopfLinkCharacter r) :=
  characters_exhaustive (simpleBasis ℂ) _ (hopfLinkCharacter_injective_of_isModular r hm) rfl

omit hm in
theorem modular_reciprocity (a i : I) :
    H a (of i.rep) / pivotalDimension ℂ P i.rep =
      H i (of a.rep) / ribbonSimpleDimension r a := by
  simp only [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,div_div]
  rw [r.sMatrix_comm ℂ a i,mul_comm]

end CatLib.SphericalCharacter
