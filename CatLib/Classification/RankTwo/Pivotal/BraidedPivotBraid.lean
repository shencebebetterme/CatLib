/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.Braided.Trivalent

public import CatLib.Classification.RankTwo.SphericalCover.Unit

public import CatLib.Classification.RankTwo.Pivotal.BraidedPivot
public import CatLib.TensorCategory.Pivotal.SelfDualLifts
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.TensorCategory.Ribbon.Vafa.Equations
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Center.Trace

/-! # Rank-two braiding on the vacuum and trivalent channels -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankTwo
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)]

/-- Braiding acts on every vacuum channel by a single nonzero scalar. -/
theorem vacuum_braiding_scalar (h : Fintype.card (SimpleClass C) = 2) (i : SimpleClass C) :
    ∃ μ : ℂˣ, ∀ a : 𝟙_ C ⟶ i.rep ⊗ i.rep, a ≫ (β_ i.rep i.rep).hom = (μ : ℂ) • a := by
  let V := 𝟙_ C ⟶ i.rep ⊗ i.rep
  have dim : Module.finrank ℂ V = 1 :=
    (Linear.homCongr ℂ (fusionUnitClassRepIso (C := C) ℂ) (Iso.refl (i.rep ⊗ i.rep))).finrank_eq.symm.trans
      (duality_channel_dimension h i)
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have span := (finrank_eq_one_iff_of_nonzero' a ha).mp dim
  obtain ⟨c,hc⟩ := span (a ≫ (β_ i.rep i.rep).hom)
  have cn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact ha (by simpa using hc.symm =≫ (β_ i.rep i.rep).inv)
  refine ⟨Units.mk0 c cn,fun f => ?_⟩
  obtain ⟨b,rfl⟩ := span f
  change (b • a) ≫ _ = c • (b • a)
  rw [Linear.smul_comp,← hc,smul_comm]

export CatLib (trivalent_monodromy nonunit_braiding_fourth)

/-- The vacuum compatibility of Corollary 2.2 follows from the braid relation
as soon as the double braiding acts by a scalar on the nonunit channel. -/
theorem Presentation.pivotal_of_nonunit_monodromy_scalar (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2)
    (hs : ∃ c : ℂ, ∀ a : P.x.rep ⟶ P.x.rep ⊗ P.x.rep, a ≫ (doubleBraiding P.x.rep P.x.rep).hom = c • a) :
    Nonempty (PivotalStructure C) := by
  let X := P.x.rep
  obtain ⟨μ,hμ⟩ := vacuum_braiding_scalar hr P.x
  have unit (f : (fusionUnitClass (C := C) ℂ).rep ⟶ X ⊗ X) :
      f ≫ (doubleBraiding X X).hom = (μ : ℂ)^2 • f := by
    let u := (fusionUnitClassRepIso (C := C) ℂ).inv
    have : IsIso u := inferInstanceAs (IsIso (fusionUnitClassRepIso (C := C) ℂ).inv)
    apply (cancel_epi u).mp
    change u ≫ f ≫ (β_ X X).hom ≫ (β_ X X).hom = _
    rw [← Category.assoc,← Category.assoc,hμ,hμ,Linear.comp_smul,smul_smul,pow_two]
  by_cases nonzero : ∃ a : X ⟶ X ⊗ X, a ≠ 0
  · obtain ⟨c,hc⟩ := hs
    obtain ⟨a,ha⟩ := nonzero
    have fourth := nonunit_braiding_fourth X (object_selfDual ℂ hr X).some μ hμ a
    change a ≫ (doubleBraiding X X).hom ≫ (doubleBraiding X X).hom = _ at fourth
    rw [← Category.assoc,hc,hc,smul_smul] at fourth
    have eq : c^2 = (μ : ℂ)^2 := by simpa [pow_two] using smul_left_injective ℂ ha fourth
    have ne : c ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at eq; exact (pow_ne_zero 2 μ.ne_zero) eq.symm
    apply P.pivotal_of_braided_channels (Units.mk0 c ne) _ hc
    intro f
    exact (unit f).trans (congrArg (· • f) eq.symm)
  · apply P.pivotal_of_braided_channels μ unit
    intro a
    have zero : a = 0 := by by_contra h; exact nonzero ⟨a,h⟩
    simp [zero]

/-- Rank-two braided categories with multiplicity at most one admit a pivotal
structure regardless of the associator. -/
theorem Presentation.pivotal_of_braided_multiplicity_le_one (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) (hn : P.n ≤ 1) : Nonempty (PivotalStructure C) := by
  apply P.pivotal_of_nonunit_monodromy_scalar hr
  let V := P.x.rep ⟶ P.x.rep ⊗ P.x.rep
  have dim : Module.finrank ℂ V = P.n := by
    have coords := (P.coordinates (P.x.rep ⊗ P.x.rep)).symm
    rw [GrothendieckRing.of_tensor, ← P.generator, ← map_mul, RingEquiv.symm_apply_apply,
      QuadraticAlgebra.omega_mul_omega_eq_mk] at coords
    have dim' : (Module.finrank ℂ V : ℤ) = P.n := congrArg QuadraticAlgebra.im coords
    exact_mod_cast dim'
  by_cases ex : ∃ a : V, a ≠ 0
  · obtain ⟨a,ha⟩ := ex
    let : Nontrivial V := ⟨_,_,ha⟩
    have rd : Module.finrank ℂ V = 1 := by have := Module.finrank_pos (R := ℂ) (M := V); omega
    have span := (finrank_eq_one_iff_of_nonzero' a ha).mp rd
    obtain ⟨c,hc⟩ := span (a ≫ (doubleBraiding P.x.rep P.x.rep).hom)
    refine ⟨c,fun f => ?_⟩
    obtain ⟨b,rfl⟩ := span f
    rw [Linear.smul_comp,← hc,smul_comm]
  · exact ⟨1,fun f => by rw [show f = 0 by by_contra hf; exact ex ⟨f,hf⟩]; simp⟩

/-- For an arbitrary braided fusion category of rank two, the remaining
pivotality criterion concerns a single endomorphism of a multiplicity space. -/
theorem Presentation.pivotal_iff_nonunit_monodromy_scalar (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) :
    Nonempty (PivotalStructure C) ↔
      ∃ c : ℂ, ∀ a : P.x.rep ⟶ P.x.rep ⊗ P.x.rep,
        a ≫ (doubleBraiding P.x.rep P.x.rep).hom = c • a := by
  refine ⟨?_,P.pivotal_of_nonunit_monodromy_scalar hr⟩
  rintro ⟨p⟩
  let r := ribbonOfSphericalPivot ℂ p (pivotal_is_spherical ℂ hr p)
  exact ⟨_,fun a => Vafa.doubleBraiding_channel ℂ r a⟩

end CatLib.RankTwo
