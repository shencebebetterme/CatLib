/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:03:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedExtension
public import CatLib.FusionCategory.Grading.PicardRecoveredSectors
public import CatLib.FusionCategory.Morita.PicardPresentation
public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange

@[expose] public section

/-!
# Charges as positive module presentations

Changes of bimodule preserve the charge precisely when their classes
in the Brauer–Picard groupoid lift through positive induction.
-/

noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
open MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear PicardModule
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {G : Type u} [Group G] {P Q : PicardMultiplication k G C}
namespace PicardMultiplication

abbrev component (P : PicardMultiplication k G C) (g : G) : BrauerPicard k C :=
  ⟨P.piece g, P.hasInverse g⟩

namespace NeutralCharge.Positive
variable {b : P.NeutralCharge} (hb : b.Positive) (g : G)
local notation "S" => picard b hb g
local notation "J" => equivalence hb g

/-- The left module of the sector, identified by the given charge. -/
def presentation : PicardModule.Presentation (P.component g) :=
  ⟨S, BrauerPicard.ofEquivalence (M := P.component g) (N := (S).positiveBimodule) (J)⟩

variable {D : PicardModule k C}

omit [CharZero k] in
theorem through_congr (K L : BrauerPicard.Change (P.component g) D.positiveBimodule)
    (i : K.functor ≅ L.functor) (X : C) (m : (P.piece g).carrier) :
    through.{u,u+1} K X m = through.{u,u+1} L X m := by
  let F := K.functor.toFunctor
  let t : K.functor.toFunctor ≅ L.functor.toFunctor := (BimoduleFunctor.forget).mapIso i
  let : F.IsEquivalence := K.toEquivalence.isEquivalence_functor
  apply Iso.ext
  apply F.map_injective
  apply (cancel_epi (μₗ F X m)).mp
  rw [through_spec]
  apply (cancel_mono (t.hom.app _)).mp
  erw [Category.assoc,t.hom.naturality,← Category.assoc]
  erw [i.hom.left X m,i.hom.right (mop X) m,Category.assoc,through_spec]
  rfl

/-- An identification of a sector with a positive model respects the
charge precisely when it lifts on left modules. -/
theorem lifts_iff (K : BrauerPicard.Change (P.component g) D.positiveBimodule) :
    (hb.presentation g).Lifts D.presentation (BrauerPicard.ofEquivalence K) ↔
      ∀ X m, (through.{u,u+1} K X m).hom = (b.iso g X m).hom := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨e,rfl⟩ := ofEquivalence_surjective (M := S) (N := D) f
    change BrauerPicard.ofEquivalence K ≫ 𝟙 D.positiveBimodule =
      BrauerPicard.ofEquivalence (M := P.component g) (N := D.positiveBimodule)
        ((J).trans ((S).bimoduleEquivalence D e)) at h
    rw [Category.comp_id] at h
    obtain ⟨i⟩ := (BrauerPicard.ofEquivalence_eq_iff _ _).mp h
    intro X m
    rw [through_congr g K _ i, hb.through_lift]
  · intro w
    obtain ⟨e,h⟩ := hb.factors g (D := D) K w
    refine ⟨ofEquivalence (M := S) (N := D) e, ?_⟩
    rw [show D.presentation.identify = 𝟙 _ from rfl,Category.comp_id]
    exact (BrauerPicard.ofEquivalence_eq_iff K ((J).trans ((S).bimoduleEquivalence D e))).mpr h

end NeutralCharge.Positive

/-- A comparison preserves both lineators of the charged sectors exactly
when it lifts between their positive presentations. -/
theorem ProductIso.preservesCharge_iff_lifts {b : P.NeutralCharge} {c : Q.NeutralCharge}
    (hb : b.Positive) (hc : c.Positive) (j : P.ProductIso Q) :
    j.PreservesCharge b c ↔ ∀ g,
      (hb.presentation g).Lifts (hc.presentation g) (BrauerPicard.ofEquivalence (j.J g)) := by
  let T (g : G) := (j.J g).trans (hc.equivalence g)
  have eq (g : G) (X : C) (m : (P.piece g).carrier) :
      μₗ (j.F g) X m ≫ (j.F g).map (through.{u,u+1} (T g) X m).hom =
        (c.iso g X ((j.F g).obj m)).hom ≫ μₗ (j.F g) (mop X) m := by
    have w := through_spec.{u,u+1} (T g) X m
    change (𝟙 _ ≫ μₗ (j.F g) X m) ≫ (j.F g).map (through.{u,u+1} (T g) X m).hom = _ at w
    rw [Category.id_comp] at w
    exact w
  constructor
  · intro h g
    suffices l : (hb.presentation g).Lifts (NeutralCharge.Positive.picard c hc g).presentation
        (BrauerPicard.ofEquivalence (T g)) by
      have r := l.comp (hc.presentation g).lifts_identify.symm
      change (hb.presentation g).Lifts (hc.presentation g)
        ((BrauerPicard.ofEquivalence (M := P.component g) (N := Q.component g) (j.J g) ≫
          (hc.presentation g).identify) ≫ inv (hc.presentation g).identify) at r
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at r
      exact r
    rw [hb.lifts_iff]
    intro X m
    let : (j.F g).IsEquivalence := (j.J g).toEquivalence.isEquivalence_functor
    apply (j.F g).map_injective
    apply (cancel_epi (μₗ (j.F g) X m)).mp
    exact (eq g X m).trans (h g X m).symm
  · intro l g X m
    have d := (l g).comp (hc.presentation g).lifts_identify
    have r := (hb.lifts_iff g (D := NeutralCharge.Positive.picard c hc g) (T g)).mp d X m
    rw [← r]
    exact eq g X m

end PicardMultiplication
end CatLib
