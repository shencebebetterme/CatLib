/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:25:15 +08:00
-/
module

public import CatLib.FusionCategory.Braid.RibbonComparison
public import CatLib.Modular.SelfCrossing
import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Reading twist scalars from the Kauffman crossing

The identity channel of a self-dual generator determines the square of
its twist. Every simple nonvacuum channel sees just the identity term of
the bracket, so the twist there is the eighth power of its coefficient.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C) {i j : SimpleClass C}

/-- A nonzero eigenvector of the unnormalized crossing suffices. No
multiplicity-one condition on the corresponding summand is needed. -/
theorem FusionCenter.twist_of_self_crossing {a : k} {f : j.rep ⟶ i.rep ⊗ i.rep}
    (hf : f ≠ 0) (w : f ≫ (β_ i.rep i.rep).hom = a • f) :
    twistScalar k r j = twistScalar k r i ^ 2 * a ^ 2 := by
  let := BraidedFusionCategory.ofExisting k C
  have t : channelCrossing k r i j f = (twistScalar k r i * a) • f := by
    change f ≫ (_ • _) = _
    rw [Linear.comp_smul,w,smul_smul]
  have u := (channelCrossing_sq k r i j f).symm
  rw [t,map_smul,t,smul_smul,← sq,mul_pow] at u
  exact smul_left_injective k hf u

namespace ArtinBraid.Kauffman
variable [ExactPairing i.rep i.rep] {A : k}

theorem twist_nonvacuum (hA : A ≠ 0)
    (hloop : η_ i.rep i.rep ≫ ε_ i.rep i.rep = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ i.rep i.rep).hom = A • 𝟙 _ + A⁻¹ • (ε_ i.rep i.rep ≫ η_ i.rep i.rep))
    (hj : j ≠ fusionUnitClass k) {f : j.rep ⟶ i.rep ⊗ i.rep} (hf : f ≠ 0) :
    twistScalar k r j = A ^ 8 := by
  have u : f ≫ ε_ i.rep i.rep = 0 := by
    by_contra h
    exact hj (SimpleClass.eq_of_nonzero_to_iso_rep (fusionUnitClassRepIso k).symm _ h)
  have w : f ≫ (β_ i.rep i.rep).hom = A • f := by
    rw [hβ,Preadditive.comp_add,Linear.comp_smul,Category.comp_id,Linear.comp_smul,
      ← Category.assoc,u,Limits.zero_comp,smul_zero,add_zero]
  have t := twist_sign_sq r.toBraidingTwist (id_nonzero i.rep) hA hloop hβ
    (twistScalar_smul_id k r i).symm
  rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hA)),one_mul] at t
  rw [twist_of_self_crossing r hf w,t,← pow_mul,← pow_add]

end ArtinBraid.Kauffman
end CatLib
