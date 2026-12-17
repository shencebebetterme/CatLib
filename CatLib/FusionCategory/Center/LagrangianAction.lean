/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:39:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.PointedPresentation
public import CatLib.FusionCategory.ExtensionAction
public import CatLib.Models.GradedVec.Twist.EtaleRegularFunctions
public import CatLib.Models.GradedVec.Twist.Reindex
public import CatLib.GroupTheory.UnitaryAssociator

/-! # Recovering the grading group from a Lagrangian algebra

Suppose L is Lagrangian in a nondegenerate braided fusion category D
and Q acts by |Q| = FPdim(L) independent algebra maps. In a pointed
presentation D ≃ᵇʳ Z(Vec_K^η), the algebra L becomes the regular
function algebra. Evaluation of translations embeds Q in K. Since
|Q| = |K|, relabeling yields an equivalence with Z(Vec_Q^ω).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false

namespace HasIndependentAction
variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    {L : Mon D} {Q : Type} [Group Q] [Finite Q]

/-- A Lagrangian with a full set of independent Q-symmetries reconstructs
a normalized U(1)-valued cocycle ω on Q and a linear braided equivalence D ≃ᵇʳ Z(Vec_Q^ω). -/
theorem exists_centerEquivalence (act : HasIndependentAction ℂ L Q)
    (lag : IsLagrangianAlgebra ℂ L.X) (nd : IsMugerNondegenerate D)
    (dim : fusionFPDim ℂ L.X = Nat.card Q) :
    ∃ (ω : Q → Q → Q → ℂˣ) (h : IsAssociatorCocycle ω),
      IsNormalizedAssociator ω ∧ IsUnitaryAssociator ω ∧
      Nonempty (LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))) := by
  let := Fintype.ofFinite Q
  let := lag.1.1.1
  obtain ⟨ρ,lin⟩ := act
  rw [Nat.card_eq_fintype_card] at dim
  have le := lin.fintype_card_le_finrank
  have ge : fusionFPDim ℂ L.X ≤ (Module.finrank ℂ (L.X ⟶ L.X) : ℝ) := by
    rw [dim]
    exact_mod_cast le
  obtain ⟨K,g,fin,η,h,n,E,card,mult⟩ :=
    CentralCondensation.exists_pointedCenter L.X lag nd ge
  have size : Fintype.card Q = Fintype.card K := Nat.cast_injective (R := ℝ) (dim.symm.trans card)
  let F := E.equiv.functor
  let T := F.mapMon.obj L
  have et : IsConnectedEtaleAlgebraObject ℂ T.X := (lag.map E.equiv).1
  obtain ⟨p,inj⟩ := TwistedGradedVec.end_embedding_of_unitMultiplicity h n T et
    (size.symm.le.trans (le.trans mult.symm.le))
  let i := p.comp ((F.mapMon.mapEnd L).comp ρ)
  have mono : Function.Injective i := by
    intro a b eq
    have m : F.mapMon.map (ρ a).asHom = F.mapMon.map (ρ b).asHom :=
      congrArg End.asHom (inj eq)
    exact lin.injective (congrArg Mon.Hom.hom (F.mapMon.map_injective m))
  let e : Q ≃* K := MulEquiv.ofBijective i ((Fintype.bijective_iff_injective_and_card i).mpr
    ⟨mono,size⟩)
  obtain ⟨ω,hω,nω,u,j,hj⟩ := h.exists_unitary n
  let := TwistedGradedVec.gaugeMonoidal h hω hj
  let U := E.trans (braidedEquivalence (TwistedGradedVec.changeTwist h hω))
  exact ⟨_,hω.comap e.toMonoidHom,nω.comap e.toMonoidHom,fun _ _ _ => u _ _ _,
    ⟨U.trans (braidedEquivalence (TwistedGradedVec.regrade e hω))⟩⟩

end HasIndependentAction
end CatLib
