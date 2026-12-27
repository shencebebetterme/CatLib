/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:22:21 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutLift
public import CatLib.FusionCategory.Center.ActionObstructionLifts

/-! # The obstruction and the twist of a monoidal action

Classes of monoidal functors from a group to the braided automorphism
groupoid are the existing classes of categorical actions. For a nondegenerate
category the twisted second cohomology of the invertible objects translates
these classes by composing the tensorators with monodromy.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut
open CategoryTheory MonoidalCategory BraidedAutEquivClass Functor.LaxMonoidal
open TensorIdentityAut BraidedEquivalenceGroupoid
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k]

section
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {G : Type (max u v)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {F D : Discrete G ⥤ BraidedAut k C} [F.Monoidal] [D.Monoidal]
    (h : ∀ g, cls (F.obj (Discrete.mk g)) = ρ g)
    (d : ∀ g, cls (D.obj (Discrete.mk g)) = ρ g)

/-- The class of a monoidal realization with the specified components. -/
def liftClass : LiftClasses ρ :=
  Quotient.mk (Lift.isomorphism ρ) (toLift F h)

theorem liftClass_eq_iff : liftClass h = liftClass d ↔ MonoidallyIsomorphic F D :=
  Quotient.eq.trans (toLift_isomorphic_iff h d)

theorem exists_liftClass (x : LiftClasses ρ) :
    ∃ (P : Discrete G ⥤ BraidedAut k C) (_ : P.Monoidal)
      (p : ∀ g, cls (P.obj (Discrete.mk g)) = ρ g), liftClass p = x := by
  obtain ⟨L,rfl⟩ := Quotient.exists_rep x
  exact ⟨L.braidedFunctor,inferInstance,L.braidedFunctor_cls,(Quotient.sound L.isomorphic_toLift).symm⟩

/-- Twisting the tensorator is composition with the corresponding
automorphism of the functor representing the product. -/
def twistedTensorator (F : Discrete G ⥤ BraidedAut k C) [F.Monoidal]
    (s : TensorIdentityAut C) (a b : G) :
    F.obj (Discrete.mk a) ⊗ F.obj (Discrete.mk b) ⟶ F.obj (Discrete.mk (a*b)) :=
  μ F (Discrete.mk a) (Discrete.mk b) ≫ (ofIdentityAut _ s).asIso.hom

variable {j : G → G → TensorIdentityAut C} (hj : IsTwistedTwoCocycle (coefficients ρ) j)

/-- Compare a lift constructed from associative comparisons directly on
the original representatives. -/
theorem associative_square_iff {R : Representatives ρ} {m : R.Comparisons}
    (p : m.Associative) (M : Lift ρ) :
    p.lift.Isomorphic M ↔
      ∃ v : R.Change M.representatives, v.Square m M.comparisons := by
  constructor
  · rintro ⟨v,hv⟩
    let w : R.Change M.representatives := { iso := v.iso, monoidal := v.monoidal }
    exact ⟨w,hv⟩
  · rintro ⟨v,hv⟩
    let w : p.lift.representatives.Change M.representatives :=
      { iso := v.iso, monoidal := v.monoidal }
    exact ⟨w,hv⟩

theorem twist_square_iff (L M : Lift ρ) :
    (L.twist hj).Isomorphic M ↔
      ∃ v : L.representatives.Change M.representatives,
        v.Square (L.comparisons.twist j) M.comparisons :=
  associative_square_iff (((L.comparisons.related_twist j).associative_iff L.associative).mpr hj) M

theorem twistedTensorator_app (a b : G) (X : C) :
    ((forget k C).map (twistedTensorator F (j a b) a b)).app X =
      (((toLift F h).comparisons.twist j).iso a b).hom.app X := by
  rw [(toLift F h).comparisons.related_twist j a b X]
  change _ ≫ (natTrans (ofIdentityAut (F.obj (Discrete.mk (a*b))) (j a b)).asIso.hom.unmop).app X = _
  rw [ofIdentityAut_app]
  rfl

theorem twist_isomorphic_iff :
    ((toLift F h).twist hj).Isomorphic (toLift D d) ↔
      ∃ i : F ≅ D, ∀ a b : G,
        twistedTensorator F (j a b) a b ≫ i.hom.app (Discrete.mk (a*b)) =
          (i.hom.app (Discrete.mk a) ⊗ₘ i.hom.app (Discrete.mk b)) ≫ μ D (Discrete.mk a) (Discrete.mk b) := by
  rw [twist_square_iff]
  constructor
  · rintro ⟨v,hv⟩
    let i := changeIso h d v
    refine ⟨i, fun a b => ?_⟩
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    apply (forget k C).map_injective
    ext X
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, twistedTensorator_app h]
    exact hv a b X
  · rintro ⟨i,hi⟩
    let v := actionChange h d i
    refine ⟨v, fun a b X => ?_⟩
    have w := hi a b
    rw [MonoidalCategory.tensorHom_def, Category.assoc] at w
    have t := NatTrans.congr_app (congrArg (forget k C).map w) X
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, twistedTensorator_app h] at t
    exact t

end

variable [IsAlgClosed k] [CharZero k]
    {C : Type (max u v)} [Category.{v} C] [BraidedFusionCategory k C]
    {G : Type (max u v)} [Group G] (ρ : G →* BraidedAutEquivClass k C)
    (nd : IsMugerNondegenerate C)

/-- The obstruction to a monoidal lift to the braided automorphism groupoid. -/
theorem exists_monoidalLift_iff :
    (∃ (F : Discrete G ⥤ BraidedAut k C) (_ : F.Monoidal),
      ∀ g, cls (F.obj (Discrete.mk g)) = ρ g) ↔ invertibleObstruction₃.{u,v} ρ nd = 0 := by
  rw [invertibleObstruction₃_eq_zero_iff_lift.{u,v}]
  exact ⟨fun ⟨F,_,h⟩ => ⟨toLift F h⟩,
    fun ⟨L⟩ => ⟨L.braidedFunctor,inferInstance,L.braidedFunctor_cls⟩⟩

variable {ρ} (L : Lift ρ) {F D : Discrete G ⥤ BraidedAut k C} [F.Monoidal] [D.Monoidal]
    (h : ∀ g, cls (F.obj (Discrete.mk g)) = ρ g)
    (d : ∀ g, cls (D.obj (Discrete.mk g)) = ρ g)

/-- The H² action on monoidal lifts, characterized by the square on actual
tensorators. The isomorphisms need not identify the two functors strictly. -/
theorem vadd_liftClass_iff
    (x : groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :
    letI := Lift.invertibleTorsor.{u,v} nd L
    x +ᵥ liftClass h = liftClass d ↔
      ∃ (j : G → G → (Skeleton C)ˣ) (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j),
        hj.cohomologyClass = x ∧ ∃ i : F ≅ D, ∀ a b : G,
          twistedTensorator F (monodromyEquiv k nd (j a b)) a b ≫ i.hom.app (Discrete.mk (a*b)) =
            (i.hom.app (Discrete.mk a) ⊗ₘ i.hom.app (Discrete.mk b)) ≫
              μ D (Discrete.mk a) (Discrete.mk b) := by
  constructor
  · intro e
    obtain ⟨j,hj,rfl⟩ := exists_twistedTwoCocycle_of_class _ x
    have t := (Lift.invertible_vadd_mk.{u,v} nd L (toLift F h) hj).symm.trans e
    exact ⟨j,hj,rfl,(twist_isomorphic_iff h d
      (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj)).mp (Quotient.exact t)⟩
  · rintro ⟨j,hj,rfl,e⟩
    refine (Lift.invertible_vadd_mk.{u,v} nd L (toLift F h) hj).trans (Quotient.sound ?_)
    exact (twist_isomorphic_iff h d
      (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj)).mpr e

end CatLib.BraidedAut
