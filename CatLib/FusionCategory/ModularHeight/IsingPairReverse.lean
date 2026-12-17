/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:19:11 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingExtension
public import CatLib.FusionCategory.ModularHeight.IsingPairProduct
public import CatLib.TensorCategory.Condensation.ReverseLocal
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Frobenius.ReverseProductTwist

/-! # Reversing the braiding of an Ising extension -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {X Y : Witt.Model ℂ}

def reverseRibbon (r : RibbonStructure X.C) : RibbonStructure X.reverse.C :=
  ⟨@Frobenius.FullFiber.reverseTwist X.C _ _ inferInstance r.toBraidingTwist, by
    intro V
    change rightAdjointMate (r.θ.inv.app V) = r.θ.inv.app (Vᘁ)
    apply (cancel_mono (r.θ.hom.app (Vᘁ))).mp
    erw [Iso.inv_hom_id_app, ← r.ribbon, ← comp_rightAdjointMate,
      Iso.hom_inv_id_app, rightAdjointMate_id]
    rfl⟩

theorem reverse_twist {r : RibbonStructure X.C} {V : X.C} {a : ℂ}
    (ha : r.θ.hom.app V = a • 𝟙 V) (nz : a ≠ 0) :
    (reverseRibbon (X := X) r).θ.hom.app V = a⁻¹ • 𝟙 V := by
  change r.θ.inv.app V = _
  apply (cancel_epi (r.θ.hom.app V)).mp
  erw [Iso.hom_inv_id_app, ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_inv_smul₀ nz]
  rfl

theorem reverse_positive {r : RibbonStructure X.C} (hr : PositiveRibbon r) :
    PositiveRibbon (reverseRibbon (X := X) r) := by
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  have h := scalar_twist_closure (C := X.reverse.C) (reverseRibbon (X := X) r)
    i.rep (i.repᘁ : X.C) (reverse_twist (X := X) (twistScalar_smul_id ℂ r i).symm
      (Vafa.twistUnit ℂ r i).ne_zero)
  exact smul_left_injective ℂ (id_nonzero (𝟙_ X.C)) (h.symm.trans (hr.reverse_closure i))

variable {a b : ℂ}

def IsingFactor.reverse (F : IsingFactor X b) (nz : b ≠ 0) : IsingFactor X.reverse b⁻¹ where
  r := reverseRibbon (X := X) F.r
  positive := reverse_positive (X := X) F.positive
  dim := F.dim
  f := F.f
  s := F.s
  fermion := ⟨F.fermion.square, by
    change (β_ F.f F.f).inv = -𝟙 _
    apply (cancel_epi (β_ F.f F.f).hom).mp
    rw [Iso.hom_inv_id, F.fermion.crossing]
    simp⟩
  simple := F.simple
  fixed := F.fixed
  spin := reverse_twist (X := X) F.spin nz

/-- Transport the factors across a linear braided equivalence. -/
def IsingFactor.map (F : IsingFactor X b) (E : LinearBraidedEquivalence ℂ X.C Y.C) :
    IsingFactor Y b := by
  let f := E.equiv.functor
  have pu : IsPseudoUnitary Y.C := by
    obtain ⟨s,h⟩ := pseudoUnitary_iff_positiveRibbon.mpr ⟨_, F.positive⟩
    let t := fun i : SimpleClass Y.C => drinfeldIso i.rep
    exact ⟨t,(categoricalDimOfIso_equivalence ℂ s t E.equiv).symm.trans
      (h.trans (congrArg Complex.ofReal (fusionGlobalFPDim_equivalence ℂ E.equiv)))⟩
  let r := (pseudoUnitary_iff_positiveRibbon.mp pu).choose
  have hr : PositiveRibbon r := (pseudoUnitary_iff_positiveRibbon.mp pu).choose_spec
  let := F.simple
  refine ⟨r, hr, (fusionGlobalFPDim_equivalence ℂ E.equiv).symm.trans F.dim, f.obj F.f,
    f.obj F.s, F.fermion.map f, simple_obj f _, ⟨Functor.Monoidal.μIso f _ _ ≪≫
      f.mapIso F.fixed.some⟩, ?_⟩
  erw [← F.positive.map_app hr f E.equiv.fullyFaithfulFunctor, F.spin, f.map_smul, f.map_id]
  rfl

abbrev ModelEquivalence (X Y : Witt.Model ℂ) := LinearBraidedEquivalence ℂ X.C Y.C

namespace IsingExtension
variable (E : IsingExtension X a b)

theorem reverse_connected :
    IsConnectedEtaleAlgebraObject (C := X.reverse.C) ℂ E.K := by
  let := E.hK.1.1
  exact ⟨⟨RightModules.commutative_reverse E.K, E.hK.1.2⟩, E.hK.2⟩

def localReverse :
    ModelEquivalence (X.condense E.K E.hK).reverse
      (X.reverse.condense E.K E.reverse_connected) := by
  letI := E.hK.1.1
  letI := LocalModules.negativeLocalMonoidal E.K
  letI := LocalModules.negativeLocalBraiding E.K
  letI := reverseBraiding (LocalModules E.K)
  refine { equiv := LocalModules.reverseEquivalence E.K
           braided := LocalModules.reverseEquivalenceBraided E.K
           additive := ?_, linear := ?_ }
  · exact ⟨by intros; rfl⟩
  · exact ⟨by intros; rfl⟩

/-- Reversal inverts both spin twists and leaves the three carriers unchanged. -/
def reverse (ha : a ≠ 0) (hb : b ≠ 0) : IsingExtension X.reverse a⁻¹ b⁻¹ where
  K := E.K
  mon := E.mon
  hK := E.reverse_connected
  F := (E.F.reverse hb).map (Y := X.reverse.condense E.K E.reverse_connected) E.localReverse
  r := reverseRibbon (X := X) E.r
  normK := E.normK
  normF := E.normF
  normS := E.normS
  twistK := by
    have h := reverse_twist (X := X) (r := E.r) (V := E.K) (a := 1)
      (by rw [one_smul, E.twistK]; rfl) one_ne_zero
    rw [inv_one, one_smul] at h
    exact h
  twistF := by
    have h := reverse_twist (X := X) (r := E.r) (V := E.F.f.obj.A) (a := -1)
      (by rw [neg_one_smul, E.twistF]; rfl) (by norm_num)
    rw [inv_neg, inv_one, neg_one_smul] at h
    exact h
  twistS := reverse_twist (X := X) E.twistS ha

end IsingExtension
end CatLib.ModularHeight
