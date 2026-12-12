module

public import CatLib.Modular.VerlindeOver

/-!
# Recovering multiplicities from Hopf-link characters

Orthogonality inverts the expansion of `[X]` in the simple basis. The
vacuum specialization computes the dimension of `Hom(𝟙, X)`. These
identities use EGNO §§8.13–8.14 and apply over the coefficient field,
even when the map `ℕ → k` need not be injective.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => ∑ i : L, d i ^ 2
local notation "χ" => hopfLinkCharacterOver k r
local notation "u" => fusionUnitClass (C := C) k

/-- For any `X`, the unnormalized Hopf pairing in row `a` is the sum
of its simple entries weighted by the multiplicities `dim Hom(i,X)`. -/
theorem hopfCharacter_expansion (a : L) (X : C) :
    χ a (GrothendieckRing.of X) * d a =
      ∑ i : L, (Module.finrank k (i.rep ⟶ X) : k) * S i a := by
  rw [GrothendieckRing.of_eq_sum_simples k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, hopfLinkCharacter_simple_over,
    mul_assoc, div_mul_cancel₀ _ (ribbonDimension_ne_zero_over k r a), r.sMatrix_comm k a i]

variable (hm : r.IsModular k)
include hm

/-- Fourier inversion for the full simple multiplicity vector. For each
`i`, weight the Hopf pairing by the dual row `S(iᘁ,−) / K`. -/
theorem finrank_hom_simple_of_characters (i : L) (X : C) :
    (Module.finrank k (i.rep ⟶ X) : k) =
      (∑ a : L, χ a (GrothendieckRing.of X) * d a * S (fusionDualClass k i) a) / K := by
  apply (eq_div_iff (ribbonGlobalDimension_ne_zero_over k r hm)).mpr
  simp_rw [hopfCharacter_expansion k r, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sMatrix_orthogonality_over k r hm]
  simp

/-- The vacuum multiplicity is `K⁻¹ ∑ a, dₐ² χₐ([X])`. -/
theorem finrank_invariants_of_characters (X : C) :
    (Module.finrank k (𝟙_ C ⟶ X) : k) =
      (∑ a : L, d a ^ 2 * χ a (GrothendieckRing.of X)) / K := by
  rw [← (Linear.homCongr k (fusionUnitClassRepIso (C := C) k) (Iso.refl X)).finrank_eq,
    finrank_hom_simple_of_characters k r hm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sMatrix_move_dual_over k r hm, sMatrix_vacuum_over, ribbonSimpleDimension_dual_over]
  ring

end CatLib.FusionCenter
