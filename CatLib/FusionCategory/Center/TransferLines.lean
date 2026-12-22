/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:32:14 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterDescent
public import CatLib.FusionCategory.Center.CharacterConstituents
public import CatLib.FusionCategory.Center.TransferAverage
public import CatLib.NumberTheory.FixedIntegers
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # The multiplicity-one summands of induction and the character table -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
variable (p : PivotalStructure C)
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting

/-- The action by postcomposition on the line over b has character χ. -/
structure Line (b : L) (χ : K →+* ℂ) : Prop where
  one : vacuum b = 1
  act : ∀ (a : K) (s : b.rep ⟶ U), transferRepresentation p b.rep a s = χ a • s

theorem line_of_vector (b : L) (v : vacuum b = 1) (χ : K →+* ℂ) (f : b.rep ⟶ U)
    (nf : f ≠ 0) (e : ∀ i : I, f ≫ transferEnd ℂ p i.rep = χ (of i.rep) • f) :
    Line p b χ := by
  refine ⟨v,fun a s => ?_⟩
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' f nf).mp ((vacuum_induction b).trans v) s
  rw [map_smul,smul_comm (χ a)]
  congr 1
  rw [← (simpleBasis (C := C) ℂ).sum_repr a]
  simp only [simpleBasis_apply,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    transferRepresentation_of,e,sum_smul,smul_assoc]

theorem line_exists (b : L) (v : vacuum b = 1) : ∃ χ, Line p b χ := by
  obtain ⟨χ,f,nf,e⟩ := character_of_line (transferRepresentation p b.rep)
    ((vacuum_induction b).trans v)
  exact ⟨χ,line_of_vector p b v χ f nf fun i => by rw [← transferRepresentation_of,e]⟩

variable [Fintype (SimpleClass (Center C))] (hs : p.IsSpherical)

omit [Fintype (SimpleClass (Center C))] in
theorem line_of_transfer (b : L) (v : vacuum b = 1) (χ : K →+* ℂ)
    (t : HasTransferCharacter p b.rep χ) : Line p b χ := by
  let a := (inductionAdjunction (C := C) ℂ).2
  let E := adjointHomLinearEquiv ℂ a b.rep (𝟙_ C)
  obtain ⟨g,ng,h⟩ := t
  obtain ⟨f,rfl⟩ := E.surjective g
  apply line_of_vector p b v χ f (fun z => ng (by rw [z,map_zero]))
  intro i
  apply E.injective
  rw [map_smul,← h]
  change (f.f ≫ (transferEnd ℂ p i.rep).f) ≫ a.counit.app _ =
    transfer p i.rep b.rep (f.f ≫ a.counit.app _)
  rw [Category.assoc,transferEnd_counit,transfer_precomp]

include hs in
theorem line_of_character (χ : K →+* ℂ) : ∃ b, Line p b χ := by
  obtain ⟨b,e⟩ := character_constituent_lines p hs (fun _ : Unit => χ) (by intro i j _; rfl)
  exact ⟨_,line_of_transfer p (b ()).val ((vacuum_induction _).symm.trans (e ()).2.2) χ (e ()).2.1⟩

namespace Line
variable {p} {b : SimpleClass (Center C)} {χ : GrothendieckRing C →+* ℂ} (l : Line p b χ)

include l
omit [Fintype (SimpleClass (Center C))] in
theorem vector : ∃ s : b.rep ⟶ U, s ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.mp (by rw [vacuum_induction,l.one]; decide)

omit [Fintype (SimpleClass (Center C))] in
theorem unique {ψ : K →+* ℂ} (m : Line p b ψ) : χ = ψ := by
  obtain ⟨s,ns⟩ := l.vector
  exact RingHom.ext fun a => smul_left_injective ℂ ns ((l.act a s).symm.trans (m.act a s))

open ModularDimension in
theorem row (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    χ.comp forgetRingHom = hopfLinkCharacter r b := by
  obtain ⟨s,ns⟩ := l.vector
  have t := transferCharacter_of_eigenline p χ s ns (fun i => by
    rw [← transferRepresentation_of]; exact l.act _ _)
  suffices (χ.comp forgetRingHom).toIntLinearMap = (hopfLinkCharacter r b).toIntLinearMap from
    RingHom.ext fun a => LinearMap.congr_fun this a
  apply (simpleBasis ℂ).ext
  intro j
  rw [simpleBasis_apply]
  change χ (forgetRingHom _) = hopfLinkCharacter r b _
  have nz := ribbonSimpleDimension_ne_zero r b
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht] at nz
  rw [forgetRingHom_of,hopfLinkCharacter_simple,sMatrix_eq_transfer_character p r ht t,
    centerDimension_eq_pivotalDimension p r ht,mul_div_cancel_right₀ _ nz]

include hs in
theorem constituent {c : L} (m : Line p c χ) : b = c := by
  let r := ribbonCenterOfSpherical ℂ p hs
  apply hopfLinkCharacter_injective_of_isModular r (centerRibbon_isModular p hs)
  exact (l.row r (centerBraidingTwist_induced p)).symm.trans (m.row r (centerBraidingTwist_induced p))

include hs in
theorem value : χ averageUnit * pivotalDimension ℂ p b.rep.1 =
    ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 := by
  obtain ⟨s,ns⟩ := l.vector
  have e := transfer_average p hs (ribbonCenterOfSpherical ℂ p hs) (centerBraidingTwist_induced p) b s
  rw [l.act,l.one,Nat.cast_one,one_mul,← mul_smul,mul_comm] at e
  exact smul_left_injective ℂ ns e

end Line

include p hs in
/-- A rational codegree that singles out one line forces integer character values. -/
theorem integral_of_unique_value (χ : K →+* ℂ) (f : ℤ)
    (v : χ averageUnit = (f : ℂ))
    (unique : ∀ (b : L) (ψ : K →+* ℂ), Line p b ψ → ψ averageUnit = (f : ℂ) → ψ = χ)
    (a : K) : ∃ m : ℤ, (m : ℂ) = χ a := by
  apply integer_of_fixed_complex (grothendieck_character_isIntegral χ a)
  intro σ
  let ψ := σ.toRingEquiv.toRingHom.comp χ
  obtain ⟨b,e⟩ := line_of_character p hs ψ
  have w : ψ averageUnit = (f : ℂ) := by
    change σ (χ _) = _
    rw [v,map_intCast]
  exact DFunLike.congr_fun (unique b ψ e w) a

end CatLib.InducedUnit
