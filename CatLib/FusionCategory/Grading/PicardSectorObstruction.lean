/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:41:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorIso
public import CatLib.FusionCategory.Grading.ProductObstruction
public import CatLib.TensorCategory.Extension.PentagonOrientation

/-! # The fourth obstruction of a braided action

For a nondegenerate braided fusion category a class of braided actions
determines a class of Picard-valued monoidal functors. Its sector products
carry balanced reassociations. Their pentagon scalar defines a class in
fourth cohomology independent of the action representative, the normalization
of the unit and the choice of reassociations. Vanishing gives a realization
by a faithfully graded fusion category for a finite grading group.

The index map allows restriction to a subgroup and removal of a universe
lift. For the whole grading group use the canonical map into its lift.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8, and Barkeshli, Bonderson, Cheng and Wang, *Symmetry fractionalization,
defects, and gauging of topological phases*.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass.LiftClasses
open CategoryTheory MonoidalCategory PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (u+1)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {H : Type u} [Group H] (nd : IsMugerNondegenerate C) (ι : H →* G) (x : LiftClasses ρ)

/-- A normalized multiplication obtained from the tensorators of a
Picard-valued action representing the prescribed lift class. -/
def HasSectors (P : PicardMultiplication k H C) : Prop :=
  letI := PicardModule.monoidal k C nd
  ∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal)
    (h : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g),
    PicardModule.liftClass nd h = x ∧ IsSectorMultiplication nd F ι P

/-- For a concrete action the comparison with the boundary is a monoidal
natural isomorphism of functors, including all tensorators. -/
theorem hasSectors_iff {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g) (P : PicardMultiplication k H C) :
    letI := PicardModule.monoidal k C nd
    letI := PicardModule.boundaryMonoidal k C nd
    HasSectors nd ι (BraidedAut.liftClass d) P ↔
      ∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal),
        MonoidallyIsomorphic (F ⋙ (boundaryEquivalence k C nd).functor) D ∧
          IsSectorMultiplication nd F ι P := by
  let := PicardModule.monoidal k C nd
  let := PicardModule.boundaryMonoidal k C nd
  constructor
  · rintro ⟨F,m,h,a,t⟩
    exact ⟨F,m,(BraidedAut.liftClass_eq_iff (boundary_lift_cls nd h) d).mp a,t⟩
  · rintro ⟨F,m,v,t⟩
    have h (g : G) : PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls =
        ρ g := by
      obtain ⟨i,_⟩ := v
      exact (boundaryEquivalence_cls k C nd _).symm.trans
        (((BraidedAut.nonempty_hom_iff _ _).mp ⟨i.hom.app (Discrete.mk g)⟩).trans (d g))
    exact ⟨F,m,h,(BraidedAut.liftClass_eq_iff (boundary_lift_cls nd h) d).mpr v,t⟩

theorem exists_sectors : ∃ P, HasSectors nd ι x P := by
  let := PicardModule.monoidal k C nd
  obtain ⟨F,m,h,q⟩ := PicardModule.exists_liftClass nd x
  obtain ⟨P,t⟩ := exists_sectorMultiplication nd F ι
  exact ⟨P,F,m,h,q,t⟩

section
variable {nd ι x} {P Q : PicardMultiplication k H C}

theorem HasSectors.hasReassociation (p : HasSectors nd ι x P) : P.HasReassociation := by
  obtain ⟨F,_,_,_,t⟩ := p
  exact t.reassociation nd F ι

theorem HasSectors.productIso (p : HasSectors nd ι x P) (q : HasSectors nd ι x Q) :
    Nonempty (P.ProductIso Q) := by
  let := PicardModule.monoidal k C nd
  obtain ⟨F,_,h,a,t⟩ := p
  obtain ⟨D,_,d,b,v⟩ := q
  exact t.productIso v ((PicardModule.liftClass_eq_iff nd h d).mp (a.trans b.symm))

/-- All systems of sectors for the lift give the same obstruction. -/
theorem HasSectors.obstruction₄_congr (p : HasSectors nd ι x P) (q : HasSectors nd ι x Q) :
    P.obstruction₄ p.hasReassociation = Q.obstruction₄ q.hasReassociation :=
  (p.productIso q).some.obstruction₄_congr _ _

end

/-- The fourth obstruction as a function on the existing torsor of lifts. -/
def sectorObstruction₄ : groupCohomology (trivialAssociatorCoefficients H kˣ) 4 :=
  (exists_sectors nd ι x).choose.obstruction₄ (exists_sectors nd ι x).choose_spec.hasReassociation

variable {nd ι x} {P : PicardMultiplication k H C}

/-- Any balanced reassociation of any sector system computes the class
by its pentagon defect. -/
theorem HasSectors.sectorObstruction₄_eq (p : HasSectors nd ι x P) {a : P.Reassociation}
    (h : P.CompatibleReassociation a) :
    sectorObstruction₄ nd ι x = h.hasDefect.obstruction₄ :=
  ((exists_sectors nd ι x).choose_spec.obstruction₄_congr p).trans
    (PicardMultiplication.obstruction₄_eq _ h)

/-- In the convention where the short pentagon path is a scalar times
the long path the cocycle represents the negative of the native class. -/
theorem HasSectors.short_defect_class (p : HasSectors nd ι x P) {a : P.Reassociation}
    (h : P.CompatibleReassociation a) :
    h.hasDefect.cocycle.inv.cohomologyClass = -sectorObstruction₄ nd ι x := by
  rw [p.sectorObstruction₄_eq h]
  exact h.hasDefect.cocycle.inv_class

/-- Vanishing is equivalent to actual solutions of the pentagon. -/
theorem HasSectors.coherent_iff (p : HasSectors nd ι x P) :
    Nonempty P.CoherentReassociation ↔ sectorObstruction₄ nd ι x = 0 := by
  rw [p.sectorObstruction₄_eq p.hasReassociation.choose_spec]
  exact p.hasReassociation.choose_spec.nonempty_coherent_iff

/-- For a fixed lift and fixed representative products the solutions,
modulo scalar tensorators, form a torsor under third cohomology. -/
@[instance_reducible] def HasSectors.coherentTorsor (p : HasSectors nd ι x P)
    (v : sectorObstruction₄ nd ι x = 0) :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients H kˣ) 3)
      (PicardMultiplication.CoherentReassociation.Classes P) :=
  (p.coherent_iff.mpr v).some.torsor

/-- Vanishing gives a realization with the prescribed products and
a scalar correction of any chosen reassociation. -/
theorem HasSectors.sectorObstruction₄_eq_zero_iff [Finite H]
    (p : HasSectors nd ι x P) {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    sectorObstruction₄ nd ι x = 0 ↔ ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) := by
  rw [p.sectorObstruction₄_eq h]
  exact h.obstruction₄_eq_zero_iff_realizable h.hasDefect

end CatLib.BraidedAutEquivClass.LiftClasses
