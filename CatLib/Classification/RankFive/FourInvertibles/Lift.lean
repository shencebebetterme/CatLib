/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:01 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Cubic
public import CatLib.Classification.RankFive.FourInvertibles.Lines
public import CatLib.CategoryTheory.Semisimple.EssentialImage

/-! # The central involution at multiplier two

The nontrivial ordinary support contains a unit or its square mapping
to the involution in C₄. The forgetful functor is fully faithful on
ordinary objects, so the lifted line has order two as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt IsNearIntegralAt.Spectrum
open IsNearIntegralAt.Spectrum.Column InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C}
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

local notation "G" => (Skeleton C)ˣ
variable [Fintype (SimpleClass (Center C))]
variable (mem : ∀ i : SimpleClass C, (invertibles ℂ C).mem i ↔ i ≠ ρ)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
include mem irr

theorem some_line (rank : Fintype.card I = 5)
    {p : PivotalStructure C} {z : SimpleClass (Center C)} (W : Column ρ p 2 z) :
    ∃ (g : G) (Y : Center C), g ≠ 1 ∧ Nonempty (Y.1 ≅ (point g).rep) := by
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  obtain ⟨T,tn,ts,tw,lift⟩ := ordinary_support h irr
  have some : ∃ j ∈ T, j ≠ U := by
    by_contra! small
    apply mass_ne_one h (mass mem rank) W mem
    obtain ⟨j,hj⟩ := tn
    rw [tw,sum_eq_single_of_mem j hj]
    · dsimp only
      rw [h.ordinary_one (fun i => (mem i).mpr) (mem_erase.mp (ts hj)).1]
      norm_num
    intro k hk ne
    exact False.elim (ne ((small k hk).trans (small j hj).symm))
  obtain ⟨j,hj,ne⟩ := some
  obtain ⟨Z,⟨e⟩⟩ := lift j hj
  obtain ⟨g,hg⟩ := point_surjective mem (mem_erase.mp (ts hj)).1
  exact ⟨g,Z,fun t => ne (by rw [← hg,t,point_one]),⟨e.symm ≪≫
    eqToIso (congrArg SimpleClass.rep hg.symm)⟩⟩

omit mem irr [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem line_label {g : G} (Y : Center C) (e : Y.1 ≅ (point g).rep) :
    ∃ j : L, IsTensorInvertible j.rep ∧ Nonempty (j.rep.1 ≅ (point g).rep) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple ((Center.forget C).obj Y) := ((point_invertible g).of_iso e.symm).simple
  let : Simple Y := simple_of_faithful_obj (Center.forget C) Y
  let j := SimpleClass.of Y
  let i : j.rep.1 ≅ (point g).rep := (Center.forget C).mapIso (SimpleClass.repOfIso Y) ≪≫ e
  refine ⟨j,tensorInvertible_of_fusionFPDim_sq ℂ j ?_,⟨i⟩⟩
  rw [← fpDim_center_underlying,fusionFPDim_iso ℂ i,
    fusionFPDim_rep_of_invertible ℂ _ (point_invertible g),one_pow]

theorem involution {l : G} (ll : l*l=1) {j : L} (inv : IsTensorInvertible j.rep)
    (e : j.rep.1 ≅ (point l).rep) :
    Nonempty (j.rep ⊗ j.rep ≅ 𝟙_ (Center C)) := by
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
  let : Simple (j.rep ⊗ j.rep) := (inv.tensor inv).simple
  let k := SimpleClass.of (j.rep ⊗ j.rep)
  let ek : k.rep.1 ≅ (point (1:G)).rep := (Center.forget C).mapIso
    (SimpleClass.repOfIso (j.rep ⊗ j.rep)) ≪≫ (e ⊗ᵢ e) ≪≫ product l l ≪≫
      eqToIso (congrArg (fun a => (point a).rep) ll)
  let eu : (u).rep.1 ≅ (point (1:G)).rep :=
    (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm ≪≫ eqToIso (congrArg SimpleClass.rep point_one.symm)
  have vanish (b : L) (t : b.rep.1 ≅ (point (1:G)).rep) : coeff b ρ = 0 := by
    change Module.finrank ℂ (ρ.rep ⟶ b.rep.1) = 0
    rw [(Linear.homCongr ℂ (Iso.refl _) t).finrank_eq,
      simpleClass_hom_finrank,ite_eq_right (Ne.symm (point_ne mem _))]
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have id := ordinary_hom h irr k (u) (vanish _ ek) (vanish _ eu)
  rw [(Linear.homCongr ℂ ek eu).finrank_eq,simpleClass_hom_finrank,ite_eq_left rfl] at id
  have eq : k = u := by split at id <;> simp_all only [one_ne_zero]
  exact ⟨(SimpleClass.repOfIso (j.rep ⊗ j.rep)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep eq) ≪≫ fusionUnitClassRepIso ℂ⟩


theorem fourth_line (rank : Fintype.card I = 5)
    {p : PivotalStructure C} {z : SimpleClass (Center C)} (W : Column ρ p 2 z)
    (f : Multiplicative (ZMod 4) ≃* (G)) :
    ∃ (g : G) (j : L), g*g ≠ 1 ∧ (g*g)*(g*g) = 1 ∧
      IsTensorInvertible j.rep ∧ Nonempty (j.rep.1 ≅ (point (g*g)).rep) ∧
      Nonempty (j.rep ⊗ j.rep ≅ 𝟙_ (Center C)) := by
  let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let g := f a
  have ne : g*g ≠ 1 := by
    rw [ne_eq,← map_mul f,map_eq_one_iff f f.injective]
    decide +kernel
  have ll : (g*g)*(g*g)=1 := by
    rw [← map_mul f,← map_mul f,map_eq_one_iff f f.injective]
    decide +kernel
  obtain ⟨l,Y,nl,⟨e⟩⟩ := some_line mem irr rank W
  have split : ∀ b : Multiplicative (ZMod 4), b ≠ 1 → b = a*a ∨ b*b = a*a := by
    decide +kernel
  have hit : l = g*g ∨ l*l = g*g := by
    obtain ⟨b,rfl⟩ := f.surjective l
    rw [← map_mul f a a,← map_mul f b b,f.injective.eq_iff,f.injective.eq_iff]
    exact split b (fun t => nl (by rw [t,map_one]))
  have found : ∃ Z : Center C, Nonempty (Z.1 ≅ (point (g*g)).rep) := by
    rcases hit with e'|e'
    · exact ⟨Y,⟨e ≪≫ eqToIso (congrArg (fun d => (point d).rep) e')⟩⟩
    exact ⟨Y ⊗ Y,⟨(e ⊗ᵢ e) ≪≫ product l l ≪≫
      eqToIso (congrArg (fun d => (point d).rep) e')⟩⟩
  obtain ⟨Z,⟨t⟩⟩ := found
  obtain ⟨j,inv,⟨w⟩⟩ := line_label Z t
  exact ⟨g,j,ne,ll,inv,⟨w⟩,involution mem irr ll inv w⟩

end CatLib.RankFive.FourInvertibles
