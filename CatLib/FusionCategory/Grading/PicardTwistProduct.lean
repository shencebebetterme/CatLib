/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTwistChange
public import CatLib.FusionCategory.Grading.PicardNeutralCrossing
public import CatLib.FusionCategory.Grading.PicardSectorObstruction

/-! # The prescribed action on normalized Picard sectors

Each sector has a twisted charge. To test multiplication, pass a charge
through the outer left action, use the balancing at the intermediate
transformed charge, and compare with the prescribed tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction BraidedAut
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k H : Type u} [Field k] [Group H] {C : Type (u+1)} [Category.{u} C]
    [BraidedFusionCategory k C]

namespace PicardMultiplication
variable {P : PicardMultiplication k H C} (b : P.NeutralCharge)
    (D : Discrete H ⥤ BraidedAut k C) [D.Monoidal]
local notation "Act" a => Functor.obj (BraidedAut.action D) (Discrete.mk a)

/-- The tensorator of a group action, specified on the actual balanced pairs. -/
structure NeutralCharge.Twist where
  charge (g : H) : TwistedCharge (Act g) (P.piece g).carrier
  product (g h : H) (X : C) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    let V := P.product g h
    let y := V.tensor.obj.toFunctor.obj (m,n)
    ((actionMul D (Discrete.mk g) (Discrete.mk h)).hom.app X) ⊵ₗ y ≫
      ((charge (g*h)).iso X y).inv ≫ (b.iso (g*h) X y).hom ≫ (V.outer.rightIso m n X).hom =
    (V.outer.leftIso ((Act g).obj ((Act h).obj X)) m n).hom ≫ V.tensor.obj.contract ((Act h).obj X)
      (((charge g).iso ((Act h).obj X) m).inv ≫ (b.iso g ((Act h).obj X) m).hom)
      (((charge h).iso X n).inv ≫ (b.iso h X n).hom)

end PicardMultiplication

namespace PicardModule
section
variable {M : Type (u+1)} [Category.{u} M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
    [BimoduleCategory C C M] {S : PicardModule k C}
    (J : BimoduleCategoryEquivalence C C M S.fusionBimodule.carrier)
    {A : C ⥤ C} [A.Monoidal] (t : TwistedCharge A S.fusionBimodule.carrier)
local notation "F" => J.functor.toFunctor

private theorem twistThrough_map (X : C) (m : M) :
    μₗ F (A.obj X) m ≫ (F).map (((t.pull F J.toEquivalence.fullyFaithfulFunctor).iso X m).inv ≫
      (through.{u,u+1} J X m).hom) =
      (t.iso X ((F).obj m)).inv ≫ μₗ F (mop X) m := by
  apply (cancel_epi (t.iso X ((F).obj m)).hom).mp
  rw [Iso.hom_inv_id_assoc, ← t.pullIso_map_assoc F J.toEquivalence.fullyFaithfulFunctor,
    ← (F).map_comp]
  change μₗ F X m ≫ (F).map ((t.pullIso F J.toEquivalence.fullyFaithfulFunctor X m).hom ≫
    (t.pullIso F J.toEquivalence.fullyFaithfulFunctor X m).inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc,through_spec]

end

variable [IsAlgClosed k] [CharZero k] {G : Type*} [Group G] {nd : IsMugerNondegenerate C}
    {F : Discrete G ⥤ PicardModule k C} [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {ι : H →* G} {P : PicardMultiplication k H C}
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]
local notation "S" a => F.obj (Discrete.mk a)
local notation "Act" a => Functor.obj (BraidedAut.action D) (Discrete.mk a)
local notation "L" => Discrete.monoidalFunctor ι ⋙ D

/-- Retain the chosen normalization of every component, hence the
specific neutral charge in the conclusion. -/
theorem normalizedCharge_twist
    (J : ∀ g, BimoduleCategoryEquivalence C C (P.piece g).carrier (S (ι g)).fusionBimodule.carrier)
    (p : ∀ g h, (P.product g h).IsProductMap (restrictedTensor nd F ι g h)
      (J g) (J h) (J (g*h)))
    (w : letI := monoidal k C nd
         letI := boundaryMonoidal k C nd
         MonoidallyIsomorphic (F ⋙ (boundaryEquivalence k C nd).functor) D) :
    Nonempty ((normalizedCharge J p).Twist L) := by
  obtain ⟨t,ht,r⟩ := exists_sectorCrossing.{u,u+1} nd F D w
  let q (g : G) := twistedCharge.{u,u+1} (S g) (t g)
  have prod (g h i : G) (e : i = g*h)
      (X : C) (m : (S g).fusionBimodule.carrier) (n : (S h).fusionBimodule.carrier) :
      let V := sectorTensorTo.{u,u+1} nd F e
      let y := V.tensor.obj.toFunctor.obj (m,n)
      ((BraidedAut.forget k C).map (μ D (Discrete.mk g) (Discrete.mk h) ≫
          D.map (Discrete.eqToHom e.symm))).app X ⊵ₗ y ≫
        ((q i).iso X y).inv ≫ (V.outer.rightIso m n X).hom =
      (V.outer.leftIso ((Act g).obj ((Act h).obj X)) m n).hom ≫ V.tensor.obj.contract ((Act h).obj X)
        (((q g).iso ((Act h).obj X) m).inv) (((q h).iso X n).inv) := by
    subst i
    dsimp only
    erw [show Discrete.eqToHom (rfl : g*h = g*h) = 𝟙 _ from rfl,D.map_id,Category.comp_id]
    exact r g h X m n
  refine ⟨{
    charge := fun g => (q (ι g)).pull (J g).functor.toFunctor
      (J g).toEquivalence.fullyFaithfulFunctor
    product := ?_ }⟩
  intro g h X m n
  let u := (actionMul L (Discrete.mk g) (Discrete.mk h)).hom.app X
  let Q := q (ι (g*h))
  dsimp only
  rw [← Category.assoc _ _ ((P.product g h).outer.rightIso m n X).hom,
    ← Category.assoc _ _ ((P.product g h).outer.rightIso m n X).hom]
  refine change_pair.{u,u+1} (J g) (J h) (J (g*h)) (l := (P.product g h).outer)
    (r := (restrictedTensor nd F ι g h).outer) ⟨(p g h).choose,(p g h).choose_spec⟩ m n
    _ _ (u ⊵ₗ _ ≫ _) _ _ (fun y => u ⊵ₗ y ≫ (Q.iso X y).inv)
    (twistThrough_map (J g) (q (ι g)) ((Act (ι h)).obj X) m)
    (twistThrough_map (J h) (q (ι h)) X n) ?_ ?_ ?_
  · rw [Functor.map_comp, ← μₗ_naturality_left_assoc, Category.assoc]
    exact congrArg (u ⊵ₗ _ ≫ ·) (twistThrough_map (J (g*h)) Q X _)
  · intro x y v
    rw [Category.assoc,action_exchange_assoc]
    apply congrArg
    apply (Iso.inv_comp_eq _).mpr
    erw [← Category.assoc,← Q.naturality, Category.assoc, Iso.hom_inv_id,Category.comp_id]
    rfl
  · rw [Category.assoc]
    exact prod _ _ _ (map_mul ι g h) X _ _

/-- A prescribed action lifts through any simultaneous normalization of
the Picard sectors, with the original tensorator. -/
theorem IsSectorMultiplication.exists_twist (s : IsSectorMultiplication nd F ι P)
    (w : letI := monoidal k C nd
         letI := boundaryMonoidal k C nd
         MonoidallyIsomorphic (F ⋙ (boundaryEquivalence k C nd).functor) D) :
    ∃ b : P.NeutralCharge, b.Positive ∧ Nonempty (b.Twist L) := by
  obtain ⟨J,p⟩ := s
  exact ⟨normalizedCharge J p,fun g => through_action.{u,u+1} (J g),normalizedCharge_twist D J p w⟩

end PicardModule
namespace BraidedAutEquivClass.LiftClasses
variable [IsAlgClosed k] [CharZero k] {G : Type (u+1)} [Group G] {nd : IsMugerNondegenerate C}
    {ρ : G →* BraidedAutEquivClass k C} {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    {ι : H →* G} {P : PicardMultiplication k H C}

/-- The twist remembers a chosen representative of the lift class,
including its tensorator, after restriction of the acting group. -/
theorem HasSectors.exists_twist {d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g}
    (p : HasSectors nd ι (BraidedAut.liftClass d) P) :
    ∃ b : P.NeutralCharge, b.Positive ∧ Nonempty (b.Twist (Discrete.monoidalFunctor ι ⋙ D)) := by
  let := PicardModule.monoidal k C nd
  let := PicardModule.boundaryMonoidal k C nd
  obtain ⟨F,m,w,s⟩ := (hasSectors_iff nd ι d P).mp p
  exact s.exists_twist D w

end BraidedAutEquivClass.LiftClasses
end CatLib
