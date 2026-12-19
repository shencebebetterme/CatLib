/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:16:18 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.Modular.Transitive.Field

/-! # Orthogonality for both ribbon structures on the transparent fermion -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits Fermionic

/-- The vacuum orbit condition on all rows. For a transparent fermion the
two normalized rows in an orbit agree, including for negative dimension. -/
def Moves (r : RibbonStructure C) : Prop :=
  ∀ i : SimpleClass C, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j, σ (ribbonSimpleDimension r j) =
    r.sMatrix ℂ i j / ribbonSimpleDimension r i

structure SuperAction (r : RibbonStructure C) : Prop where
  slight : IsSlightlyDegenerate ℂ C
  move : Moves r

structure OddLine (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] where
  f : SimpleClass C
  fermion : IsFermion f.rep
  center : ∀ i : SimpleClass C, (∀ Y, Centralizes i.rep Y) ↔ i = fusionUnitClass ℂ ∨ i = f
  no_fixed : ∀ i : SimpleClass C, ¬ Nonempty (f.rep ⊗ i.rep ≅ i.rep)

namespace OddLine

def ofCenter (s : SuperCenter ℂ C) : OddLine C := by
  let X := s.F.obj (SVec.oddLine ℂ)
  have h : IsFermion X := oddLine.map s.F
  let := h.simple
  let f := SimpleClass.of X
  let e : f.rep ≅ X := SimpleClass.repOfIso X
  refine ⟨f,Fermionic.transport h e,fun i => ?_,fun i w => ?_⟩
  case refine_2 =>
    exact SVec.oddLine_tensor_not_iso ℂ s.F i.rep
      ((s.transparent X).mp (s.F.obj_mem_essImage _) _) ⟨whiskerRightIso e.symm _ ≪≫ w.some⟩
  constructor
  · intro hi
    rcases s.simple_iso_unit_or_odd i.rep hi with a | b
    · let := FusionCategory.simpleUnit (C := C) ℂ
      exact Or.inl (i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr a))
    · exact Or.inr (i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr b))
  · intro hi
    apply (s.transparent _).mp
    rcases hi with rfl | rfl
    · exact ⟨𝟙_ _,⟨(Functor.Monoidal.εIso s.F).symm ≪≫ (fusionUnitClassRepIso ℂ).symm⟩⟩
    · exact ⟨_,⟨e.symm⟩⟩

variable (B : OddLine C)

/-- The permutation induced by tensoring on the left by the fermion. -/
def flip : Equiv.Perm L := tensorSimplePerm B.f.rep B.fermion.square.some

omit [Fintype (SimpleClass C)] in
theorem twice (i : L) : B.flip (B.flip i) = i := B.flip.symm_apply_apply i

def rep (i : L) : (B.flip i).rep ≅ B.f.rep ⊗ i.rep :=
  tensorSimplePermRep B.f.rep B.fermion.square.some i

omit [Fintype (SimpleClass C)] in
theorem central (Y : C) : Centralizes B.f.rep Y := (B.center _).mpr (.inr rfl) Y



omit [Fintype (SimpleClass C)] in
theorem free (i : L) : B.flip i ≠ i := by
  intro eq
  exact B.no_fixed i ⟨(B.rep i).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq)⟩

omit [Fintype (SimpleClass C)] in
theorem vacuum : B.flip u = B.f := by
  have e := B.rep u ≪≫ whiskerLeftIso B.f.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ B.f.rep
  exact (B.flip u).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨e⟩).trans B.f.of_rep)



variable (r)

theorem dimension (i : L) : d (B.flip i) = d B.f * d i := by
  have a := congrArg (hopfLinkCharacter r (fusionUnitClass ℂ))
    ((GrothendieckRing.of_iso (B.rep i)).trans (GrothendieckRing.of_tensor _ _))
  rw [map_mul] at a
  simpa only [← simpleBasis_apply,Transitive.vacuum] using a

theorem sign : d B.f = 1 ∨ d B.f = -1 := by
  have a := B.dimension r B.f
  have b : B.flip B.f = u := by rw [← B.vacuum,B.twice]
  rw [b,ribbonDimension_vacuum,← sq] at a
  exact sq_eq_one_iff.mp a.symm

omit [Fintype (SimpleClass C)] in
theorem translate (i j k : L) :
    fusionMultiplicity ℂ (B.flip i).rep j.rep (B.flip k).rep =
      fusionMultiplicity ℂ i.rep j.rep k.rep := by
  let e := whiskerRightIso (B.rep i) j.rep ≪≫ α_ _ _ _
  exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans
    (tensorSimplePerm_multiplicity B.f.rep B.fermion.square.some k _)


theorem orthogonal (i j : L) :
    ∑ a : L, S i a * conj (S j a) =
      (if i = j then D else 0) + (if B.flip i = j then d B.f * D else 0) := by
  have ne : u ≠ B.f := B.vacuum ▸ (B.free u).symm
  have e (l : L) : (if ∀ Y, Centralizes l.rep Y then d l * D else 0) =
      (if l = u then D else 0) + (if l = B.f then d B.f * D else 0) := by
    rw [B.center]
    by_cases hu : l = u
    · subst l
      have one : d u = 1 := ribbonDimension_vacuum_over ℂ r
      simp [one, ne]
    by_cases hf : l = B.f
    · subst l
      simp [hu]
    simp [hu, hf]
  have other := B.translate (B.flip i) (fusionDualClass ℂ j) u
  rw [B.twice, B.vacuum] at other
  rw [gram]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, other, Fermionic.Sector.at_unit, ite_mul, one_mul, zero_mul]


/-- Take the smaller of the two labels in an arbitrary numbering. -/
def chosen (i : L) : Prop :=
  Fintype.equivFin L i < Fintype.equivFin L (B.flip i)

abbrev Label := { i : L // B.chosen i }

theorem complementary (i : L) : B.chosen (B.flip i) ↔ ¬ B.chosen i := by
  unfold chosen
  rw [B.twice, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left ((Fintype.equivFin L).injective.ne (B.free i)))

theorem distinct (i j : B.Label) : B.flip i.val ≠ j.val := by
  intro e
  exact (B.complementary i.val).mp (e.symm ▸ j.property) i.property

/-- Label the simples by an orbit and a parity bit. -/
def labels : B.Label × Bool ≃ L where
  toFun x := if x.2 then B.flip x.1.val else x.1.val
  invFun i := if h : B.chosen i then (⟨i,h⟩, false)
    else (⟨B.flip i,(B.complementary i).mpr h⟩, true)
  left_inv := by
    rintro ⟨i, _ | _⟩
    · simp [i.property]
    · simp [B.complementary, i.property, B.twice]
  right_inv := by
    intro i
    by_cases h : B.chosen i <;> simp [h, B.twice]


end OddLine

end CatLib.Transitive
