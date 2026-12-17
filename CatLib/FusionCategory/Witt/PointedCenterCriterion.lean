/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:47:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedCenter
public import CatLib.FusionCategory.Witt.LagrangianFunctions
public import CatLib.FusionCategory.Center.PointedPresentation

/-! # The Lagrangian-subcategory criterion for a pointed center

A Lagrangian copy of Rep(G) supplies its regular function algebra A.
Right A-modules form the de-equivariantization. Its rank is dim End(A),
which equals its global FP dimension, so it is pointed. Central induction
then exhibits the original category as its center (EGNO 9.13.5–6).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter CentralCondensation
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type v} [Category.{u} D] [BraidedFusionCategory k D]

/-- A Lagrangian subcategory identifies the ambient braided category with
the center of a cocycle-twisted category of graded vector spaces. -/
theorem HasLagrangianRepresentation.exists_pointedCenter (nd : IsMugerNondegenerate D)
    (lag : HasLagrangianRepresentation k D) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ)
      (h : IsAssociatorCocycle ω), Nonempty (LinearBraidedEquivalence k D (Center (TwistedGradedVec ω h))) := by
  obtain ⟨H, grp, ft, F, br, add, tens, full, hF⟩ := lag
  let L := (Deequivariantization.algebra F).X
  have alg : IsLagrangianAlgebra k L := Deequivariantization.representationAlgebra_lagrangian F nd hF
  have rank := Deequivariantization.representationAlgebra_rank F
  let original : BraidedCategory D := inferInstance
  let := alg.1.1.1
  let comm := RightModules.commutative_reverse L
  let nr := nondegenerate_reverse nd
  let := reverseBraiding D
  let := comm
  have rev : IsLagrangianAlgebra k L := ⟨⟨⟨comm, alg.1.1.2⟩, alg.1.2⟩, alg.2⟩
  let := RightModules.rigid k L rev.1.1.2
  let := RightModules.fusion k L rev.1
  let := PointedFusionCategory.ofExisting k (RightModules L) (pointed_of_end_finrank L rev nr rank.le)
  obtain ⟨G, group, finite, ω, h, E, lin, ⟨mon⟩⟩ :=
    PointedFusionCategory.exists_twistedGradedEquivalence (C := RightModules L) k
  let J := induction L
  let : J.IsEquivalence := lagrangian_induction k L rev nr
  let brJ := inductionBraided L
  let T := (braidedEquivalence (k := k) E).symm
  let e := J.asEquivalence.trans T.equiv
  let braiding := @Functor.Braided.instComp _ _ _ original _ _ _ _ _ _ _ _
    J T.equiv.functor brJ T.braided
  let addJ := inductionAdditive k L
  let linJ := inductionLinear k L
  exact ⟨G, group, finite, ω, h, ⟨@LinearBraidedEquivalence.mk k _ D _
    _ _ _ _ original _ _ _ _ _ e braiding (inferInstanceAs (J ⋙ T.equiv.functor).Additive)
    (inferInstanceAs ((J ⋙ T.equiv.functor).Linear k))⟩⟩

/-- EGNO 9.13.5 with an actual cocycle and a braided tensor equivalence in
the center clause. -/
theorem lagrangianRepresentation_iff_pointedCenter (nd : IsMugerNondegenerate D) :
    HasLagrangianRepresentation k D ↔
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ)
      (h : IsAssociatorCocycle ω), Nonempty (LinearBraidedEquivalence k D (Center (TwistedGradedVec ω h))) := by
  refine ⟨HasLagrangianRepresentation.exists_pointedCenter k nd, ?_⟩
  rintro ⟨G, group, finite, ω, h, ⟨E⟩⟩
  let := Fintype.ofFinite G
  exact PointedFusionCategory.hasLagrangianRepresentation_of_center k E.symm nd

section GroupTheoretical
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- EGNO 9.13.6. The pointed Morita partner in the reverse direction is
the category of graded spaces obtained by de-equivariantizing the center. -/
theorem groupTheoretical_iff_lagrangianRepresentation :
    IsGroupTheoreticalFusion k C ↔ HasLagrangianRepresentation k (Center C) := by
  refine ⟨IsGroupTheoreticalFusion.hasLagrangianRepresentation k, ?_⟩
  intro lag
  obtain ⟨G, group, finite, ω, h, ⟨E⟩⟩ :=
    lag.exists_pointedCenter k (isMugerNondegenerate_center k)
  let M : FusionModel k := { carrier := TwistedGradedVec ω h, fusion := inferInstance }
  refine ⟨M, TwistedGradedVec.pointed ω h, E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y r f g t eq
  have he : t = r • f + g := Center.ext _ _ eq
  rw [he, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

end GroupTheoretical
end CatLib
