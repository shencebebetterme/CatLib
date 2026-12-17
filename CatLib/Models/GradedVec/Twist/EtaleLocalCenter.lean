/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:40:08 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleLocalCover
public import CatLib.Models.GradedVec.Twist.EtaleUnitary
public import CatLib.FusionCategory.Center.LagrangianAction

/-! # Local modules of a twisted equivariant subgroup algebra

Davydov–Simmons, *On Lagrangian algebras in group-theoretical braided
fusion categories*, Theorem 2.20. The extension A(H,F) → A(F,F)
recovers the grading group H/F by its action on the local Lagrangian.
The associator on simple modules supplies the quotient cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter LocalModules
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
namespace TwistedEtaleDatum
local notation "𝒜" => Mon.X (P.algebra h n)
local notation "Q" => P.H ⧸ P.F.subgroupOf P.H

/-- For A = A(H,F,γ,ε), there is a normalized U(1)-valued cocycle η on Q = H/F
and a ℂ-linear braided tensor equivalence Z(Vec_G^ω)_A⁰ ≃ᵇʳ Z(Vec_Q^η). -/
theorem exists_local_center_equivalence :
    ∃ (η : (Q) → (Q) → (Q) → ℂˣ) (hη : IsAssociatorCocycle η),
      IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules (𝒜)) (Center (TwistedGradedVec η hη))) := by
  let := braidedFusion ℂ (𝒜) (P.connectedEtale h n)
  let := (braidedFusion ℂ (𝒜) (P.connectedEtale h n)).rigid
  have nd := nondegenerate ℂ (𝒜) (P.connectedEtale h n)
    (isMugerNondegenerate_center ℂ (C := TwistedGradedVec ω h))
  exact (P.localCover_action h n).exists_centerEquivalence
    (P.localCover_lagrangian h n) nd (P.localCover_fpDim h n)

variable {A : Mon (Center (TwistedGradedVec ω h))} [IsCommMonObj A.X]

/-- A presentation e : A ≅ A(H,F,γ,ε) yields a braided equivalence on
the original category of local A-modules. The extension is pulled back along e. -/
theorem local_center_of_iso (et : IsConnectedEtaleAlgebraObject ℂ A.X)
    (e : A ≅ P.algebra h n) :
    ∃ (η : (Q) → (Q) → (Q) → ℂˣ) (hη : IsAssociatorCocycle η),
      IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη))) := by
  let f := e.hom ≫ P.inclusion h n
  let nd := isMugerNondegenerate_center ℂ (C := TwistedGradedVec ω h)
  have fixed (q : Q) : f ≫ (P.quotientAction h n q).asHom = f := by
    unfold f
    rw [Category.assoc,P.inclusion_quotientAction]
  have act := independentAction_of_extension ℂ (P.quotientAction h n) f fixed
    (P.quotientAction_independent h n)
  have lag := (fromExtension_lagrangian_iff ℂ f.hom et (P.cover.connectedEtale h n) nd).mpr
    ((P.cover.lagrangian_iff h n).mpr rfl)
  have eq : fusionFPDim ℂ A.X = fusionFPDim ℂ (𝒜) :=
    fusionFPDim_iso ℂ ((Mon.forget _).mapIso e)
  have dim := (fromExtension_fpDim_iff ℂ f.hom et (Nat.card (Q))).mpr
    (by rw [eq]; exact P.cover_fpDim h n)
  let := braidedFusion ℂ A.X et
  let := (braidedFusion ℂ A.X et).rigid
  exact act.exists_centerEquivalence lag (nondegenerate ℂ A.X et nd) dim

end TwistedEtaleDatum

namespace TwistedGradedVec

/-- Classification and condensation for an arbitrary connected étale algebra A.
For |ω| = 1 the data γ, ε and the induced associator η all take values in U(1).
The dimension, Lagrangian criterion and local equivalence concern A itself. -/
theorem connectedEtale_condensation (u : IsUnitaryAssociator ω)
    (A : Mon (Center (TwistedGradedVec ω h))) (et : IsConnectedEtaleAlgebraObject ℂ A.X) :
    letI := et.1.1
    letI := braidedFusion ℂ A.X et
    letI := (braidedFusion ℂ A.X et).rigid
    ∃ P : TwistedEtaleDatum ω, P.IsUnitary ∧ Nonempty (A ≅ P.algebra h n) ∧
      fusionFPDim ℂ A.X = (P.H.index : ℝ) * Nat.card P.F ∧
      (IsLagrangianAlgebra ℂ A.X ↔ P.F = P.H) ∧
      let Q := P.H ⧸ P.F.subgroupOf P.H
      fusionGlobalFPDim (C := LocalModules A.X) ℂ = (Nat.card Q : ℝ) ^ 2 ∧
      ∃ (η : Q → Q → Q → ℂˣ) (hη : IsAssociatorCocycle η),
        IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧
        Nonempty (LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη))) := by
  let := et.1.1
  let := braidedFusion ℂ A.X et
  let := (braidedFusion ℂ A.X et).rigid
  obtain ⟨P,unit,⟨e⟩⟩ := (connectedEtale_iff_unitaryDatum h n u A).mp et
  have eq : fusionFPDim ℂ A.X = fusionFPDim ℂ (P.algebra h n).X :=
    fusionFPDim_iso ℂ ((Mon.forget _).mapIso e)
  refine ⟨P,unit,⟨e⟩,eq.trans (P.fpDim h n),?_,?_,P.local_center_of_iso h n et e⟩
  · rw [← P.lagrangian_iff h n,IsLagrangianAlgebra,IsLagrangianAlgebra,
      and_iff_right et,and_iff_right (P.connectedEtale h n),eq]
  · let nd := isMugerNondegenerate_center ℂ (C := TwistedGradedVec ω h)
    rw [LocalModules.globalFPDim ℂ A.X et nd,eq,
      ← LocalModules.globalFPDim ℂ _ (P.connectedEtale h n) nd]
    exact P.local_globalFPDim h n

/-- For unitary ω the Lagrangian models require just H ≤ G and a
circle-valued γ with dγ = (ω|_H)⁻¹. The action is forced by γ. -/
theorem lagrangian_iff_circle_fullSupport (u : IsUnitaryAssociator ω)
    (A : Mon (Center (TwistedGradedVec ω h))) :
    IsLagrangianAlgebra ℂ A.X ↔
      ∃ (H : Subgroup G) (γ : H → H → Circle)
        (law : IsSubgroupAlgebraCochain ω H (fun f g => Circle.toUnits (γ f g))),
        Nonempty (A ≅ law.fullSupport.algebra h n) := by
  constructor
  · intro lag
    obtain ⟨P,unit,e,_,criterion,_⟩ := connectedEtale_condensation h n u A lag.1
    refine ⟨P.F,unit.gammaCircle,?_⟩
    have eq : (fun f g => Circle.toUnits (unit.gammaCircle f g)) = P.γ :=
      funext fun _ => funext fun _ => Units.ext rfl
    rw [eq]
    exact ⟨P.assoc,congrArg (fun D : TwistedEtaleDatum ω => Nonempty (A ≅ D.algebra h n))
      (P.eq_fullSupport (criterion.mp lag)) ▸ e⟩
  · rintro ⟨H,γ,law,e⟩
    exact (lagrangian_iff_fullSupport h n A).mpr ⟨H,_,law,e⟩

end TwistedGradedVec
end CatLib
