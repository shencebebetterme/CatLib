/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:46:56 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.ModularRestrictions
public import CatLib.Classification.RankFive.Izumi.SmallRestrictions
public import CatLib.Classification.RankFive.Izumi.CentralSign
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # Centrality of the nontrivial invertible in the positive Izumi–Xu row -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "L" => SimpleClass (Center C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (R)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "r" => restriction e

include h hs hp in
theorem sign_row : ∃ z : L, (r z).IsSign := by
  obtain ⟨⟨a,u,y,ha⟩,⟨b,v,x,hb⟩,⟨c,k,l,_⟩⟩ := induced_rows h p hs hp
  have sa := vacuum_four u (cross_bound h a) y
  have sb := vacuum_four v (cross_bound h b) x
  have s := symmetry p hs a b ha hb sa.2.2 sb.2.2
  have ab : a ≠ b := by
    intro eq
    rw [← eq] at s
    exact delta_odd _ (by rw [sa.2.1]) (by omega)
  have mate := restriction_mate h p hs hp a b ha hb
  let P : Profile L := {
    row := r
    unit := fusionUnitClass ℂ
    plus := a
    minus := b
    unit_row := unit_restriction h
    plus_row := sa
    minus_row := sb
    symmetry := s
    cross := cross_bound h
    norm := weight_norm h
    norm' := difference_norm h
    vacuum := weight_vacuum h
    doublet := weight_doublet h
    orthogonal := weight_orthogonal h
    mate := mate
    no_small := no_three_dimensional h a b c ab ⟨u,y⟩ ⟨v,x⟩ ⟨k,l⟩ mate
    left_integral := fun z => integral_entry h p hs hp z a (ha z)
    right_integral := fun z => integral_entry h p hs hp z b (hb z)
    verlinde := cubic_integral h p hs hp a b ha hb }
  exact P.exists_sign


omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem sign_iso {z : L} (s : (r z).IsSign) : Nonempty (z.rep.1 ≅ (e 1).rep) := by
  obtain ⟨u,g,d,x,y⟩ := s
  refine iso_of_simple_multiplicities ℂ _ _ ?_
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  change r z i = _
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases i <;> norm_num [u,g,d,x,y]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
include h in
theorem sign_square : Nonempty ((e 1).rep ⊗ (e 1).rep ≅ 𝟙_ C) := by
  obtain ⟨d⟩ : Nonempty ((e 1).rep ⊗ (e 1).rep ≅ (e 0).rep) := by
    refine iso_of_simple_multiplicities ℂ _ _ ?_
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    change categoryTable ℂ e 1 1 i = _
    rw [h]
    simp only [Equiv.apply_eq_iff_eq]
    exact (by decide : ∀ i, T 1 1 i = if i = 0 then 1 else 0) i
  rw [unit_label h] at d
  exact ⟨d ≪≫ fusionUnitClassRepIso ℂ⟩

end CatLib.RankFive.Izumi
