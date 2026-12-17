/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.SignedTrace
public import CatLib.Classification.RankTwo.Pivotal.SphericalPurity

/-! # The signed dimension equation and spherical descent

The unit summand in X ⊗ X has multiplicity one and positive sign. Tensor
multiplicativity and the two sign subspaces account for the other summands.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.RankTwo

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep)) (hu : UnitChannelsPositive hδ s)

omit [Fintype (SimpleClass C)] in
include hu in
/-- The distinguished lift of the tensor unit has dimension one: the positive
unit multiplication identifies its dimension with its square. -/
theorem quantumDimension_unit_lift :
    quantumDimension ℂ (s (fusionUnitClass ℂ)).1.hom = 1 := by
  let e := fusionUnitClass (C := C) ℂ
  let m := (whiskerRightIso (fusionUnitClassRepIso (C := C) ℂ) e.rep ≪≫ λ_ e.rep).symm
  let t := (s e).tensor hδ (s e)
  let d := quantumDimension ℂ (s e).1.hom
  have hi : d = quantumDimension ℂ t.1.hom :=
    FusionCenter.quantumDimension_conjugate ℂ m _ _ (hu e e e (Or.inl rfl) m.hom)
  have hmul : quantumDimension ℂ t.1.hom = d * d := quantumDimension_tensor ℂ _ _
  have hn : d ≠ 0 := fun h => simple_leftQuantumTrace_ne_zero ℂ e.rep (s e).1
    ((map_eq_zero_iff (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
      (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm.injective).mp h)
  change d = 1
  apply (mul_left_cancel₀ hn)
  simpa using (hi.trans hmul).symm

include hu in
/-- The signed fusion character equation for the nonunit simple of a rank-two category. -/
theorem nonunit_quantumDimension_square (h : Fintype.card (SimpleClass C) = 2)
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) :
    let T := channelOperator (s x) ((s x).tensor hδ (s x))
    let d := quantumDimension ℂ (s x).1.hom
    d ^ 2 = 1 + ((Module.finrank ℂ (T.eigenspace 1) : ℂ) - Module.finrank ℂ (T.eigenspace (-1))) * d := by
  classical
  intro T d
  let e := fusionUnitClass (C := C) ℂ
  let t := (s x).tensor hδ (s x)
  let U := channelOperator (s e) t
  have hpos : U.eigenspace 1 = ⊤ := by
    apply top_unique; intro a _
    exact (mem_positive_channels (s e) t a).mpr (hu x x e (Or.inr (Or.inr rfl)) a)
  have htotal := fusionMultiplicity_unit ℂ x x
  rw [dualClass_fixed ℂ h x, ite_eq_left rfl] at htotal
  have hdim : Module.finrank ℂ (e.rep ⟶ x.rep ⊗ x.rep) = 1 := by exact_mod_cast htotal
  have hposDim : Module.finrank ℂ (U.eigenspace 1) = 1 := by rw [hpos, finrank_top, hdim]
  have hnegDim : Module.finrank ℂ (U.eigenspace (-1)) = 0 := by
    have dim : Module.finrank ℂ (U.eigenspace 1) + Module.finrank ℂ (U.eigenspace (-1)) = 1 :=
      (signed_multiplicities_add (s e) t).trans hdim
    omega
  have hne : e ≠ x := hx.symm
  have all : (Finset.univ : Finset (SimpleClass C)) = {e, x} :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [Finset.card_pair hne, h]) |>.symm
  have he : quantumDimension ℂ (s e).1.hom = 1 := quantumDimension_unit_lift hδ s hu
  have hm : quantumDimension ℂ t.1.hom = d * d := quantumDimension_tensor ℂ _ _
  rw [pow_two, ← hm, quantumDimension_eq_signed_sum s t, all, Finset.sum_pair hne]
  change ((Module.finrank ℂ (U.eigenspace 1) : ℂ) - Module.finrank ℂ (U.eigenspace (-1))) *
      quantumDimension ℂ (s e).1.hom + _ = _
  rw [hposDim, hnegDim, he]
  norm_num
  rfl

include hu in
/-- Proposition 2.1 after fixing the canonical fourth duality and its unit channels.
ENO integrality is the remaining numerical input. -/
theorem spherical_of_dimension_quotient (h : Fintype.card (SimpleClass C) = 2)
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) :
    let d := quantumDimension ℂ (s x).1.hom
    let u : ℂ := simpleDimension (fusionMultiplicity ℂ x.rep x.rep x.rep)
    IsIntegral ℤ ((1 + d ^ 2) / (1 + u ^ 2)) → AdmitsSphericalStructure C := by
  intro d u hq
  exact spherical_of_signed_dimension_quotient h δ hδ s x hx hu (nonunit_quantumDimension_square hδ s hu h x hx) hq

end CatLib.RankTwo
