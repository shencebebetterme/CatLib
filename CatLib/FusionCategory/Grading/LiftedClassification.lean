/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:06:03 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.FusionCategory.Grading.LiftedUniverse
public import CatLib.FusionCategory.Grading.LiftedTwistChange
public import CatLib.FusionCategory.Grading.LiftedTwistReindex

/-! # The fourth obstruction and the fiber over a fixed action

For any finite grading group, a single torsor structure on the equivalence
classes of extensions agrees with twisting the associativity constraints
in every small presentation. Both the marking and the comparison with the
prescribed lift enter the equivalence relation.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalSimplex
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type u} [Group G] [Finite G] {H : Type (max u v)} [Group H]
    (nd : IsMugerNondegenerate C)
    {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
local notation "H³" => scalarCohomologyULift H kˣ 3
local notation "H⁴" => scalarCohomologyULift H kˣ 4

namespace LiftedExtension
variable (E F : LiftedExtension L)

/-- The normalized associator twist can be witnessed on a small group
mapping isomorphically to the given grading group. -/
def IsTwistULift (ξ : H³) (E F : LiftedExtension L) : Prop :=
  ∃ (J : Type u) (_ : Group J) (_ : Finite J) (i : J ≃* H),
    IsTwist (scalarULiftEquiv kˣ i 3 ξ) (E.reindex i) (F.reindex i)

include nd in
/-- Any one small model suffices to test the twist relation. -/
theorem isTwistULift_iff (e : G ≃* H) (ξ : H³) :
    IsTwistULift ξ E F ↔
      IsTwist (scalarULiftEquiv kˣ e 3 ξ) (E.reindex e) (F.reindex e) := by
  refine ⟨?_,fun t => ⟨G,inferInstance,inferInstance,e,t⟩⟩
  rintro ⟨J,_,_,i,t⟩
  let j := e.trans i.symm
  have b := (isTwist_reindex_iff nd (E.reindex i) (F.reindex i) j _).mpr t
  have h : j.trans i = e := by ext x; exact i.apply_symm_apply (e x)
  rw [isTwist_reindex_trans_iff nd, scalarULiftEquiv_trans, h] at b
  exact b

include nd in
/-- Compute the twist of a given cocycle by twisting the associators in
a presentation. The input may be unnormalized. -/
theorem isTwistULift_cocycle_iff (e : G ≃* H) {z : H → H → H → kˣ}
    (hz : IsAssociatorCocycle z) :
    IsTwistULift (hz.map MulEquiv.ulift.symm.toMonoidHom).cohomologyClass E F ↔
      ((E.reindex e).cocycleTwist nd (hz.comap e.toMonoidHom)).IsEquivalent (F.reindex e) := by
  rw [isTwistULift_iff nd E F e, hz.uliftEquiv_class_up e,
    isTwist_iff nd _ _ (hz.comap e.toMonoidHom)]

end LiftedExtension

namespace BraidedAut
variable (L)
local notation "κ₄" => fourthKInvariant k C nd

/-- The sector condition on a small model, with coefficients and class
on the original group. -/
def IsFourthObstructionULift (x : H⁴) : Prop :=
  ∃ (J : Type u) (_ : Group J) (e : J ≃* H),
    IsFourthObstruction nd (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)
      (scalarULiftEquiv kˣ e 4 x)

variable [Finite H]

theorem isFourthObstructionULift_iff (x : H⁴) :
    IsFourthObstructionULift nd L x ↔ x = fourthPullbackULift L κ₄ := by
  constructor
  · rintro ⟨J,_,e,h⟩
    exact (isFourthObstruction_reindex_iff nd L e x).mp h
  · intro h
    let e : Shrink.{u} H ≃* H := Shrink.mulEquiv
    exact ⟨_,_,e,(isFourthObstruction_reindex_iff nd L e x).mpr h⟩

/-- When the universal obstruction vanishes, twisting determines the
torsor completely, including its difference map. -/
theorem liftedExtension_torsor_ulift (h : fourthPullbackULift L κ₄ = 0) :
    ∃! T : AddTorsor H³ (LiftedExtension.Classes L), ∀ (ξ : H³) (E F : LiftedExtension L),
      T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwistULift ξ E F := by
  let e : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H e.symm.toEquiv
  obtain ⟨T,t⟩ := liftedExtension_torsor_reindex nd L e h
  have w (ξ : H³) (E F : LiftedExtension L) :
      T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwistULift ξ E F :=
    (t ξ E F).trans (LiftedExtension.isTwistULift_iff nd E F e ξ).symm
  exact ⟨T,w,fun _ s => addTorsor_ext_of_quotient fun ξ E F =>
    (s ξ E F).trans (w ξ E F).symm⟩

/-- One universal class for every prescribed lift. The pentagon witness,
the vanishing criterion, and the simply transitive action all refer to
the given group, with the coefficient universe raised as needed for its
bar resolution. -/
theorem fourth_obstruction_classification_ulift :
    ∃ κ : FourthCohomology (BraidedAut k C) kˣ,
      (∀ κ', IsFourthKInvariant k C nd κ' ↔ κ' = κ) ∧
      ∀ (D : Discrete H ⥤ BraidedAut k C) [D.Monoidal],
        (∀ x, IsFourthObstructionULift nd D x ↔ x = fourthPullbackULift D κ) ∧
        (Nonempty (LiftedExtension D) ↔ fourthPullbackULift D κ = 0) ∧
        (fourthPullbackULift D κ = 0 →
          ∃! T : AddTorsor H³ (LiftedExtension.Classes D), ∀ (ξ : H³) (E F : LiftedExtension D),
            T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwistULift ξ E F) :=
  ⟨κ₄,isFourthKInvariant_iff k C nd,fun D _ =>
    ⟨isFourthObstructionULift_iff nd D,nonempty_liftedExtension_iff_fourthPullbackULift nd D,
      liftedExtension_torsor_ulift nd D⟩⟩

end BraidedAut
namespace LiftedExtension
variable {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]

/-- Choosing an extension as origin classifies the other extensions by
the unique cohomology class translating that origin to them. -/
theorem classifiedBy_twist (X : LiftedExtension D) :
    ClassifiedBy (equivalence D) (fun Y => (X.classification nd).symm Y.classOf) (fun _ => True) :=
  ClassifiedBy.ofLabels (X.classification nd).symm (fun _ => rfl)

end LiftedExtension

end CatLib
