/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:26:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwoPrimeSolvability
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Pointed.SizedWitness

/-! # Symmetric cases of the group-theoretical criterion

Tannakian reconstruction identifies C with Rep(G) as a linear tensor category.
For a symmetric fusion category over ℂ, Deligne's super-Tannakian classification
changes the symmetry on Rep(G) while keeping its tensor product. In both cases
the induced equivalence of Drinfeld centers transports a pointed Morita witness.

The pointed witness can also be realized in the object and morphism universes
of C, including when they differ from those of the representation category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v u' v' w
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Transport a pointed Morita witness through a linear tensor equivalence.
The witness retains its own universes even when the source and target differ. -/
theorem IsGroupTheoreticalFusion.witnessOfTensorEquivalence
    {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type u'} [Category.{v'} D] [FusionCategory k D]
    (h : IsGroupTheoreticalFusion k D) (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    ∃ P : FusionModel.{u',v',w} k, IsPointedTensorCategory (C := P.carrier) ∧
      HaveEquivalentCenters k C P.carrier := by
  obtain ⟨P, pointed, centers⟩ := h
  obtain ⟨T⟩ := centers.nonempty_linearBraidedEquivalence
  let E := (FusionCenter.braidedEquivalence (k := k) e).trans T
  refine ⟨P, pointed, E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y r f g t eq
  have ht : t = r • f + g := Center.ext _ _ eq
  rw [ht, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

/-- Group-theoretical fusion categories are invariant under linear tensor equivalence. -/
theorem IsGroupTheoreticalFusion.ofTensorEquivalence
    {k : Type w} [Field k] [IsAlgClosed k]
    {C D : Type u} [Category.{v} C] [FusionCategory k C] [Category.{v} D] [FusionCategory k D]
    (h : IsGroupTheoreticalFusion k D) (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    IsGroupTheoreticalFusion k C := h.witnessOfTensorEquivalence e

/-- Every Tannakian fusion category in characteristic zero has a pointed Morita partner. -/
theorem IsTannakian.pointedMoritaWitness {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]
    (tan : IsTannakian k C) : ∃ P : FusionModel.{w+1,w,w} k,
      IsPointedTensorCategory (C := P.carrier) ∧ HaveEquivalentCenters k C P.carrier := by
  obtain ⟨G, grp, finite, ⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k C).mp tan
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (FiniteGroupRepresentations.groupTheoretical k G).witnessOfTensorEquivalence E.equiv

/-- The Tannakian case of EGNO 9.14.14 and 9.14.15. No nilpotence is needed. -/
theorem IsTannakian.groupTheoretical {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]
    (tan : IsTannakian k C) : IsGroupTheoreticalFusion k C := by
  obtain ⟨P, pointed, centers⟩ := tan.pointedMoritaWitness
  exact groupTheoretical_of_pointedPartner pointed centers

/-- Super-Tannakian reconstruction over ℂ supplies a pointed Morita partner
through the underlying tensor equivalence with Rep(G). -/
theorem pointedMoritaWitness_of_symmetric (C : Type u) [Category.{v} C] [FusionCategory ℂ C]
    [SymmetricCategory C] : ∃ P : FusionModel.{1,0,0} ℂ,
      IsPointedTensorCategory (C := P.carrier) ∧ HaveEquivalentCenters ℂ C P.carrier := by
  obtain ⟨G, grp, finite, z, central, involution, ⟨E⟩⟩ := exists_super_rep_equivalence C
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : BraidedCategory (FDRep ℂ G) := (Tannaka.representationSymmetry ℂ z central involution).toBraidedCategory
  exact (FiniteGroupRepresentations.groupTheoretical ℂ G).witnessOfTensorEquivalence E.equiv

/-- Every symmetric fusion category over ℂ is group-theoretical, in particular
the symmetric case of the integral nilpotent criterion in EGNO 9.14.15. -/
theorem groupTheoretical_of_symmetric (C : Type u) [Category.{v} C] [FusionCategory ℂ C]
    [SymmetricCategory C] : IsGroupTheoreticalFusion ℂ C := by
  obtain ⟨P, pointed, centers⟩ := pointedMoritaWitness_of_symmetric C
  exact groupTheoretical_of_pointedPartner pointed centers

end CatLib
