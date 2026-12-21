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
section
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {D : Type*} [Category.{0} D] [FusionCategory 𝕜 D] [BraidedCategory D]
    {L : Mon D} {Q : Type} [Group Q] [Finite Q]

/-- Keep the unit multiplicities for all objects, so that the simple
constituents of L can be read off in the newly constructed center. -/
theorem exists_marked_center_over (ρ : Q →* End L)
    (faithful : Function.Injective fun q => (ρ q).asHom.hom)
    (lag : IsLagrangianAlgebra 𝕜 L.X) (nd : IsMugerNondegenerate D)
    (dim : fusionFPDim 𝕜 L.X = Nat.card Q)
    (ge : fusionFPDim 𝕜 L.X ≤ (Module.finrank 𝕜 (L.X ⟶ L.X) : ℝ)) :
    ∃ (ω : Q → Q → Q → 𝕜ˣ) (h : IsAssociatorCocycle ω)
      (E : LinearBraidedEquivalence 𝕜 D (Center (TwistedGradedVec ω h))),
      IsNormalizedAssociator ω ∧
      ∀ X : D, Module.finrank 𝕜 ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank 𝕜 (X ⟶ L.X) := by
  let := Fintype.ofFinite Q
  let := lag.1.1.1
  rw [Nat.card_eq_fintype_card] at dim
  have le : Fintype.card Q ≤ Module.finrank 𝕜 (L.X ⟶ L.X) := by
    rw [dim] at ge
    exact_mod_cast ge
  obtain ⟨K,g,fin,η,h,n,E,card,mult⟩ :=
    CentralCondensation.exists_pointedCenter_with_multiplicities L.X lag nd ge
  have size : Fintype.card Q = Fintype.card K := Nat.cast_injective (R := ℝ) (dim.symm.trans card)
  let F := E.equiv.functor
  let T := F.mapMon.obj L
  have et : IsConnectedEtaleAlgebraObject 𝕜 T.X := (lag.map E.equiv).1
  obtain ⟨p,inj⟩ := TwistedGradedVec.end_embedding_of_unitMultiplicity h n T et
    (size.symm.le.trans (le.trans (mult L.X).symm.le))
  let i := p.comp ((F.mapMon.mapEnd L).comp ρ)
  have mono : Function.Injective i := by
    intro a b eq
    have m : F.mapMon.map (ρ a).asHom = F.mapMon.map (ρ b).asHom :=
      congrArg End.asHom (inj eq)
    exact faithful (congrArg Mon.Hom.hom (F.mapMon.map_injective m))
  let e : Q ≃* K := MulEquiv.ofBijective i ((Fintype.bijective_iff_injective_and_card i).mpr
    ⟨mono,size⟩)
  let B := TwistedGradedVec.regrade e h
  refine ⟨_,h.comap e.toMonoidHom,E.trans (braidedEquivalence B),n.comap e.toMonoidHom,fun X => ?_⟩
  exact (unitMultiplicity_map 𝕜 B (E.equiv.functor.obj X)).trans (mult X)

end

variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    {L : Mon D} {Q : Type} [Group Q] [Finite Q]

/-- Over the complex numbers one can also choose a unitary cocycle. -/
theorem exists_marked_center (ρ : Q →* End L)
    (faithful : Function.Injective fun q => (ρ q).asHom.hom)
    (lag : IsLagrangianAlgebra ℂ L.X) (nd : IsMugerNondegenerate D)
    (dim : fusionFPDim ℂ L.X = Nat.card Q)
    (ge : fusionFPDim ℂ L.X ≤ (Module.finrank ℂ (L.X ⟶ L.X) : ℝ)) :
    ∃ (ω : Q → Q → Q → ℂˣ) (h : IsAssociatorCocycle ω)
      (E : LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))),
      IsNormalizedAssociator ω ∧ IsUnitaryAssociator ω ∧
      ∀ X : D, Module.finrank ℂ ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank ℂ (X ⟶ L.X) := by
  let := Fintype.ofFinite Q
  obtain ⟨η,h,E,n,mult⟩ := exists_marked_center_over ρ faithful lag nd dim ge
  obtain ⟨ω,hω,nω,u,j,hj⟩ := h.exists_unitary n
  let := TwistedGradedVec.gaugeMonoidal h hω hj
  let A := TwistedGradedVec.changeTwist h hω
  refine ⟨ω,hω,E.trans (braidedEquivalence A),nω,u,fun X => ?_⟩
  exact (unitMultiplicity_map ℂ A (E.equiv.functor.obj X)).trans (mult X)

/-- A Lagrangian with a full set of independent Q-symmetries reconstructs
a normalized U(1)-valued cocycle ω on Q and a linear braided equivalence D ≃ᵇʳ Z(Vec_Q^ω). -/
theorem exists_centerEquivalence (act : HasIndependentAction ℂ L Q)
    (lag : IsLagrangianAlgebra ℂ L.X) (nd : IsMugerNondegenerate D)
    (dim : fusionFPDim ℂ L.X = Nat.card Q) :
    ∃ (ω : Q → Q → Q → ℂˣ) (h : IsAssociatorCocycle ω),
      IsNormalizedAssociator ω ∧ IsUnitaryAssociator ω ∧
      Nonempty (LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))) := by
  let := Fintype.ofFinite Q
  obtain ⟨ρ,lin⟩ := act
  have ge : fusionFPDim ℂ L.X ≤ (Module.finrank ℂ (L.X ⟶ L.X) : ℝ) := by
    rw [dim,Nat.card_eq_fintype_card]
    exact_mod_cast lin.fintype_card_le_finrank
  obtain ⟨ω,h,E,n,u,_⟩ := exists_marked_center ρ lin.injective lag nd dim ge
  exact ⟨ω,h,n,u,⟨E⟩⟩

end HasIndependentAction
end CatLib
