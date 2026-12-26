/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:39:57 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryExtension
public import CatLib.FusionCategory.Dimension.UnitaryRibbon
public import CatLib.FusionCategory.Unitarity.Equivalences

/-! # Minimal extensions with specified dagger, ribbon and unitary inclusion -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

open Functor.Monoidal

variable [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

/-- A minimal modular extension with a dagger, positive unitary modular ribbon
and fully faithful unitary braided inclusion preserving the positive twist. -/
def UnitaryExtends (B : SuperWitt.Model ℂ) [CStarCategory B.C] (X : Witt.Model ℂ) : Prop :=
  ∃ (_c : CStarCategory X.C) (_u : UnitaryMonoidalCategory X.C)
    (s : RibbonStructure X.C) (i : LinearBraidedEmbedding ℂ B.C X.C),
    IsUnitaryRibbon s ∧ s.IsModular ℂ ∧ SuperWitt.IsMinimalExtension B X i ∧
    Unitary.IsUnitary i.F ∧ ∀ r : RibbonStructure B.C, PositiveRibbon r → ∀ V,
      i.F.map (r.θ.hom.app V) = s.θ.hom.app (i.F.obj V)

/-- A given embedding can be made unitary up to a braided monoidal comparison. -/
theorem unitary_inclusion [CStarCategory X.C] [UnitaryMonoidalCategory X.C]
    (i : LinearBraidedEmbedding ℂ B.C X.C) :
    ∃ j : LinearBraidedEmbedding ℂ B.C X.C, Unitary.IsUnitary j.F ∧
      ∃ t : i.F ≅ j.F, t.hom.IsMonoidal := by
  let := UnitaryFusionCategory.ofExisting B.C
  let := UnitaryFusionCategory.ofExisting X.C
  let := i.ff.full
  let := i.ff.faithful
  obtain ⟨G,t,u⟩ := Unitary.unitary_model i.F
  let := Functor.Full.of_iso t
  let := Functor.Faithful.of_iso t
  let := Functor.additive_of_iso t
  let := Functor.linear_of_iso ℂ t
  let := Functor.Monoidal.transport t
  let := natTransIsMonoidal_of_transport t
  let : G.Braided := { Functor.Monoidal.transport t,Functor.LaxBraided.ofNatIso t with }
  exact ⟨{ F := G, ff := Functor.FullyFaithful.ofFullyFaithful G },u,⟨t,
    natTransIsMonoidal_of_transport t⟩⟩

theorem unitary_iff : UnitaryExtends B X ↔ Extends B X ∧ HasUnitary X ∧ IsPseudoUnitary X.C := by
  constructor
  · rintro ⟨c,u,s,i,hs,_,h,_,_⟩
    exact ⟨⟨i,h⟩,⟨c,u⟩,pseudoUnitary_iff_positiveRibbon.mpr ⟨s,hs.positive⟩⟩
  rintro ⟨⟨i,h⟩,⟨c,u⟩,pu⟩
  let := UnitaryFusionCategory.ofExisting X.C
  let : UnitaryBraidedFusionCategory X.C := {
    toBraidedFusionCategory := X.fusion
    cstar := c
    unitaryMonoidal := u
    braiding_unitary := Unitary.automatic_braiding }
  obtain ⟨s,hs⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  obtain ⟨j,hj,_⟩ := unitary_inclusion i
  exact ⟨c,u,s,j,(isUnitaryRibbon_iff_positive s).mpr hs,
    s.isModular_iff_isMugerNondegenerate.mpr X.nd,
    (SuperWitt.isMinimalExtension_iff j).mpr ((SuperWitt.isMinimalExtension_iff i).mp h),
    hj,fun r hr => hr.map_app hs j.F j.ff⟩

omit [CStarCategory B.C] [UnitaryMonoidalCategory B.C] in
/-- Positivity and unitarizability of the ambient category suffice for the
shift, independently of the choice of a dagger on the base. -/
theorem Extends.shift_positive (t : Extends B X) (x : HasUnitary X)
    (p : IsPseudoUnitary X.C) (y : HasUnitary Y) (f : Y.HasFermion)
    (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, Extends B U ∧ HasUnitary U ∧ IsPseudoUnitary U.C ∧
      classOf U = classOf X + classOf Y := by
  obtain ⟨U,u,r,d,w⟩ := t.unitary_shift x y f dy
  let := SimpleClass.fintype ℂ Y.C
  have q : IsPseudoUnitary Y.C := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ⟨4,by norm_num; exact dy⟩
  exact ⟨U,r,u,w p q,d⟩

theorem UnitaryExtends.shift (h : UnitaryExtends B X) (y : HasUnitary Y)
    (f : Y.HasFermion) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, UnitaryExtends B U ∧ classOf U = classOf X + classOf Y := by
  obtain ⟨t,x,p⟩ := unitary_iff.mp h
  obtain ⟨U,r,u,q,d⟩ := t.shift_positive x p y f dy
  exact ⟨U,unitary_iff.mpr ⟨r,u,q⟩,d⟩

end CatLib.Fermionic
