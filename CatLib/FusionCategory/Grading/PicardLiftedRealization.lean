/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:17:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardLiftCrossing
public import CatLib.FusionCategory.Grading.SectorRealization
public import CatLib.FusionCategory.Grading.MarkedCrossedRealization

/-! # Realizing the prescribed braided action on a Picard extension

The fourth obstruction detects actual crossed realizations of the specified
sector products, with a comparison to the prescribed action. The comparison
remembers its tensorator, so every scalar twist realizes the same lift.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C}

namespace PicardMultiplication.CompatibleReassociation
variable {a : P.Reassociation} {b : P.NeutralCharge}
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    (h : P.CompatibleReassociation a) (hb : b.Positive) (t : b.Twist L)
include h hb t

/-- The prescribed action, with a graded equivalence to the specified completion. -/
theorem exists_lifted (j : (P.homogeneousGrading a).Correction) :
    ∃ E : LiftedExtension L,
      Nonempty (E.extension.total.grading.GradedEquivalence (h.system j).grading) := by
  let := h.centerBraided j b hb
  obtain ⟨f,g,d,l,image⟩ := h.centerFunctor_image j b
  apply (h.system j).exists_lifted (h.centerFunctor j b) L image
  intro D _ _ _ _ _ γ B I _ c r
  exact ⟨sectorCrossings t h j B hb I c r⟩

/-- This holds for every specified scalar solution to the pentagon. -/
theorem lifted_realizable_iff (s : G → G → G → kˣ) :
    (∃ R : (P.homogeneousGrading a).FusionRealization s,
      ∃ E : LiftedExtension L, R.HasTarget E.extension.total) ↔
      ∀ Z, ((P.homogeneousGrading a).rescale s).PentagonAt Z := by
  refine ⟨fun ⟨R,_⟩ => R.pentagon,fun w => ?_⟩
  let j : (P.homogeneousGrading a).Correction := ⟨s,w⟩
  obtain ⟨E,⟨e⟩⟩ := h.exists_lifted hb t j
  exact ⟨h.realizeGradedModel j E.extension.faithful e,E,
    E.extension.total.action,E.extension.total.tensorAction,E.extension.total.crossing,rfl⟩

end PicardMultiplication.CompatibleReassociation

namespace BraidedAutEquivClass.LiftClasses
variable {H : Type (u+1)} [Group H] {ρ : H →* BraidedAutEquivClass k C}
    {nd : IsMugerNondegenerate C} {ι : G →* H}
    {D : Discrete H ⥤ BraidedAut k C} [D.Monoidal]
    {d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g}
local notation "L" => Discrete.monoidalFunctor ι ⋙ D
local notation "x" => BraidedAut.liftClass d

/-- Vanishing of the fourth obstruction with specified sector products is
equivalent to a crossed realization with the prescribed lift. -/
theorem HasSectors.sectorObstruction₄_eq_zero_iff_lifted (p : HasSectors nd ι (x) P)
    {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    sectorObstruction₄ nd ι (x) = 0 ↔
      ∃ s, ∃ R : (P.homogeneousGrading a).FusionRealization s,
        ∃ E : LiftedExtension (L), R.HasTarget E.extension.total := by
  obtain ⟨b,hb,⟨t⟩⟩ := p.exists_twist
  rw [p.sectorObstruction₄_eq_zero_iff h]
  exact exists_congr (fun s => (h.realizable_iff s).trans
    (h.lifted_realizable_iff hb t s).symm)

/-- Every representative of the lift class is realized if the obstruction vanishes. -/
theorem exists_lifted (v : sectorObstruction₄ nd ι (x) = 0) : Nonempty (LiftedExtension (L)) := by
  obtain ⟨P,p⟩ := exists_sectors nd ι (x)
  obtain ⟨a,h⟩ := p.hasReassociation
  obtain ⟨_,_,E,_⟩ := (p.sectorObstruction₄_eq_zero_iff_lifted h).mp v
  exact ⟨E⟩

open PicardMultiplication.CoherentReassociation

theorem HasSectors.lifted_twist (p : HasSectors nd ι (x) P) (c : P.CoherentReassociation)
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    ∃ R : (P.homogeneousGrading c.val).FusionRealization z,
      ∃ E : LiftedExtension (L), R.HasTarget E.extension.total := by
  obtain ⟨b,hb,⟨t⟩⟩ := p.exists_twist
  apply (c.property.1.lifted_realizable_iff hb t _).mpr
  apply (P.scale_pentagon_iff c.val z).mp
  rw [← c.twist_val hz]
  exact (c.twist hz).property.2

/-- Changing the coherent associator by a third cohomology class does
not change the prescribed lift. -/
theorem HasSectors.lifted_vadd_iff (p : HasSectors nd ι (x) P)
    (v : sectorObstruction₄ nd ι (x) = 0) (c e : P.CoherentReassociation)
    (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    letI := p.coherentTorsor v
    ξ +ᵥ classOf c = classOf e ↔
      ∃ (z : G → G → G → kˣ) (hz : IsAssociatorCocycle z), IsNormalizedAssociator z ∧
        hz.cohomologyClass = ξ ∧
        (∃ R : (P.homogeneousGrading c.val).FusionRealization z,
          ∃ E : LiftedExtension (L), R.HasTarget E.extension.total) ∧
        ∃ J : P.BalancedTensorator, J.Intertwines (c.twist hz).val e.val := by
  rw [p.marked_vadd_iff v c e ξ]
  constructor
  · rintro ⟨z,hz,n,q,_,w⟩
    exact ⟨z,hz,n,q,p.lifted_twist c hz,w⟩
  · rintro ⟨z,hz,n,q,_,w⟩
    exact ⟨z,hz,n,q,p.marked_twist c hz,w⟩

/-- The associated class of a concrete marked extension can be prescribed. -/
theorem exists_representing (e : G ≃* H) (y : LiftClasses ρ)
    (v : sectorObstruction₄ nd e.toMonoidHom y = 0) :
    ∃ E : BraidedCrossedExtension k G C, E.RepresentsClass e y := by
  obtain ⟨Y,m,a,rfl⟩ := BraidedAut.exists_liftClass y
  obtain ⟨E⟩ := exists_lifted v
  exact ⟨E.extension,Y,m,a,rfl,⟨E.lift⟩⟩

end BraidedAutEquivClass.LiftClasses
namespace BraidedAut
open BraidedAutEquivClass.LiftClasses

variable {H : Type (u+1)} [Group H] (e : G ≃* H) (nd : IsMugerNondegenerate C)
    {ρ : G →* BraidedAutEquivClass k C}
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (d : ∀ g, cls (D.obj (Discrete.mk g)) = ρ g)

/-- The class represented by an action of the grading group itself.
The change of universe is confined to the group of sector labels. -/
def liftClassAlong : BraidedAutEquivClass.LiftClasses (ρ.comp e.symm.toMonoidHom) :=
  liftClass (F := Discrete.monoidalFunctor e.symm.toMonoidHom ⋙ D)
    (ρ := ρ.comp e.symm.toMonoidHom) (fun h => d (e.symm h))

/-- Realize an action indexed by the grading group, without modifying the
specified functor or its tensorator in the result. -/
theorem nonempty_liftedExtension
    (v : sectorObstruction₄ nd e.toMonoidHom (liftClassAlong e d) = 0) :
    Nonempty (LiftedExtension D) := by
  unfold liftClassAlong at v
  obtain ⟨E⟩ := exists_lifted v
  have q := (E.extension.admits_lift_iff _).mp ⟨E.lift⟩
  obtain ⟨s⟩ := (E.extension.admits_lift_iff D).mpr
    (q.trans (MonoidallyIsomorphic.discrete_cancel e D))
  exact ⟨⟨E.extension,s⟩⟩

end BraidedAut
end CatLib
