/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:36:22 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.BraidedRows
public import CatLib.FusionCategory.Sphericalization.SignedDimensionCharacter

/-! # Complex characters of the negative sign quotient

The pullbacks along the two sign specializations exhaust the characters
of the cover. If the cover has commuting fusion rules this gives enough
complex characters in the negative sector.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace IntrinsicSphericalization
open CentralInvolution

local notation "V" => GrothendieckRing (Cover C)
local notation "O" => (GrothendieckRing C →+* ℂ)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "q" => quotientMap (signClass C + 1)

theorem signed_rows_of_cover_commute (comm : ∀ x y : V, Commute x y) :
    Nonempty (SimpleClass C ≃ K) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨a,h⟩ := Codegree.rows_of_commute comm
  let e := Equiv.ofBijective a h
  let := Fintype.ofEquiv _ e
  let neg : K → (V →+* ℂ) := fun χ => χ.comp q
  have neg_inj : Function.Injective neg := by
    intro χ ψ eq
    refine RingHom.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (TwoSidedIdeal.span ({signClass C+1} : Set V)).ringCon.mk'_surjective y
    exact DFunLike.congr_fun eq x
  let := Fintype.ofInjective neg neg_inj
  obtain ⟨φ,-⟩ := exists_ordinaryQuotientEquiv C
  let π : V →+* GrothendieckRing C := φ.toRingHom.comp (quotientMap (signClass C-1))
  let pos : O → (V →+* ℂ) := fun χ => χ.comp π
  have pos_surj : Function.Surjective π :=
    φ.surjective.comp (TwoSidedIdeal.span ({signClass C-1} : Set V)).ringCon.mk'_surjective
  have pos_inj : Function.Injective pos := by
    intro χ ψ eq
    refine RingHom.ext fun y => ?_
    obtain ⟨x,rfl⟩ := pos_surj y
    exact DFunLike.congr_fun eq x
  let := Fintype.ofInjective pos pos_inj
  have all : Function.Surjective (Sum.elim pos neg) := by
    intro χ
    rcases eq_or_eq_neg_of_sq_eq_sq (χ (signClass C)) 1
        (by rw [← map_pow,(signClass_central_involution C).2,map_one,one_pow]) with z|z
    · let v := quotientLift (signClass C - 1) χ.toIntAlgHom (by
        change χ _ = 0
        rw [map_sub,map_one,z,sub_self])
      refine ⟨Sum.inl (v.toRingHom.comp φ.symm.toRingHom),RingHom.ext fun x => ?_⟩
      change v (φ.symm (φ _)) = _
      rw [φ.symm_apply_apply]
      rfl
    · exact ⟨Sum.inr (signedCharacterOf C χ z),signedCharacterOf_pullback C χ z⟩
  have total := Fintype.card_le_of_surjective _ all
  rw [← Fintype.card_congr e,← Fintype.card_congr (simpleClasses C),Fintype.card_prod,
    Fintype.card_bool,Fintype.card_sum] at total
  have p := card_le_of_distinct_characters (simpleBasis (C := C) ℂ) (id : O → O)
    Function.injective_id
  have m := card_le_of_distinct_characters (signedGrothendieckBasis C) (id : K → K)
    Function.injective_id
  exact ⟨Fintype.equivOfCardEq (by omega)⟩

end IntrinsicSphericalization
end CatLib
