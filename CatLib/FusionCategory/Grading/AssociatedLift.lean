/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:37:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedEquivalence
public import CatLib.FusionCategory.BraidedAutTwist

/-! # The associated class of a marked crossed extension

A change of universe of the finite grading group transports the action.
The prescribed lift class agrees with the associated one precisely when a
comparison of the actual ambient translations exists.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass CrossedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
universe u v w

namespace MonoidallyIsomorphic
variable {G H A : Type*} [Group G] [Group H] [Category* A] [MonoidalCategory A]
    (e : G ≃* H)
local notation "J" => Discrete.monoidalFunctor e.toMonoidHom
local notation "K" => Discrete.monoidalFunctor e.symm.toMonoidHom

theorem discrete_cancel (T : Discrete G ⥤ A) [T.Monoidal] :
    MonoidallyIsomorphic ((J) ⋙ (K) ⋙ T) T := by
  let i : (J) ⋙ (K) ≅ 𝟭 (Discrete G) := Discrete.natIso fun g =>
    eqToIso (congrArg Discrete.mk (e.symm_apply_apply g.as))
  have h : MonoidallyIsomorphic ((J) ⋙ (K)) (𝟭 _) :=
    ⟨i,⟨Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩⟩
  exact (assoc _ _ _).symm.trans ((h.whiskerRight T).trans
    ⟨Functor.leftUnitor T,inferInstanceAs (Functor.leftUnitor T).hom.IsMonoidal⟩)

theorem discrete_change (T : Discrete G ⥤ A) [T.Monoidal]
    (L : Discrete H ⥤ A) [L.Monoidal] :
    MonoidallyIsomorphic T ((J) ⋙ L) ↔ MonoidallyIsomorphic ((K) ⋙ T) L :=
  ⟨fun h => (h.whiskerLeft _).trans (discrete_cancel e.symm L),
   fun h => (discrete_cancel e T).symm.trans (h.whiskerLeft _)⟩

end MonoidallyIsomorphic

namespace BraidedCrossedExtension
variable {k G : Type w} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {H : Type (max u v)} [Group H] (E : BraidedCrossedExtension k G C) (e : G ≃* H)

abbrev classesAlong : H →* BraidedAutEquivClass k C :=
  E.classes.comp e.symm.toMonoidHom

abbrev actionAlong : Discrete H ⥤ BraidedAut k C :=
  Discrete.monoidalFunctor e.symm.toMonoidHom ⋙ E.associatedLift.braidedFunctor

theorem actionAlong_cls (h : H) :
    BraidedAut.cls ((E.actionAlong e).obj (Discrete.mk h)) = E.classesAlong e h :=
  E.associatedLift.braidedFunctor_cls (e.symm h)

def associatedClass : LiftClasses (E.classesAlong e) :=
  BraidedAut.liftClass (E.actionAlong_cls e)

theorem comparison_iff_class {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
    (d : ∀ h, BraidedAut.cls (L.obj (Discrete.mk h)) = E.classesAlong e h) :
    Nonempty (LiftComparison E.inclusion (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) ↔
      E.associatedClass e = BraidedAut.liftClass d := by
  rw [E.admits_lift_iff,MonoidallyIsomorphic.discrete_change,associatedClass,BraidedAut.liftClass_eq_iff]

variable {ρ : H →* BraidedAutEquivClass k C}

/-- An action representative of the given class agrees with the
translations of the marked extension. -/
def RepresentsClass (x : LiftClasses ρ) : Prop :=
  ∃ (L : Discrete H ⥤ BraidedAut k C) (_ : L.Monoidal)
    (d : ∀ h, BraidedAut.cls (L.obj (Discrete.mk h)) = ρ h),
    BraidedAut.liftClass d = x ∧
      Nonempty (LiftComparison E.inclusion (Discrete.monoidalFunctor e.toMonoidHom ⋙ L))

/-- Recovering the action class from the actual comparison, including its
underlying homomorphism. -/
theorem representsClass_iff (x : LiftClasses ρ) :
    E.RepresentsClass e x ↔ ∃ p : E.classesAlong e = ρ, p ▸ E.associatedClass e = x := by
  constructor
  · rintro ⟨L,t,d,rfl,a⟩
    obtain ⟨i,_⟩ := (MonoidallyIsomorphic.discrete_change e E.associatedLift.braidedFunctor L).mp
      ((E.admits_lift_iff _).mp a)
    have p : E.classesAlong e = ρ := by
      ext h
      exact (E.actionAlong_cls e h).symm.trans ((BraidedAut.nonempty_hom_iff _ _).mp
        ⟨i.hom.app (Discrete.mk h)⟩ |>.trans (d h))
    subst ρ
    exact ⟨rfl,(E.comparison_iff_class e d).mp a⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨E.actionAlong e,inferInstance,E.actionAlong_cls e,rfl,
      (E.comparison_iff_class e (E.actionAlong_cls e)).mpr rfl⟩

theorem representsClass_iff_comparison {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
    (d : ∀ h, BraidedAut.cls (L.obj (Discrete.mk h)) = ρ h) :
    E.RepresentsClass e (BraidedAut.liftClass d) ↔
      Nonempty (LiftComparison E.inclusion (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) := by
  refine ⟨fun w => ?_,fun h => ⟨L,inferInstance,d,rfl,h⟩⟩
  obtain ⟨p,q⟩ := (E.representsClass_iff e _).mp w
  subst ρ
  exact (E.comparison_iff_class e d).mpr q

section

variable {B : Type (max u v)} [Category.{v} B] [BraidedFusionCategory k B]
    (X : BraidedCrossedExtension k G B)
theorem obstruction₃_eq_zero [CharZero k] (nd : IsMugerNondegenerate B) :
    invertibleObstruction₃.{u,v} (X.classesAlong e) nd = 0 :=
  (BraidedAut.exists_monoidalLift_iff.{u,v} _ nd).mp
    ⟨X.actionAlong e,inferInstance,X.actionAlong_cls e⟩

end

end BraidedCrossedExtension
end CatLib
