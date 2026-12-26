/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:58:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRestrictions
public import CatLib.FusionCategory.Center.PivotalChargeUniqueness
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Translation of the central spectrum by grading characters

Tensoring with another central lift of the unit preserves all
restriction multiplicities. Balancing multiplies the twist by the
scalar of the corresponding automorphism on the given simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)

omit [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
private theorem translate_unit_twist (s : TensorIdentityAut C) :
    (ribbonCenterOfSpherical ℂ p hs).θ.hom.app s.centralUnit = 𝟙 _ := by
  let t := centerBraidingTwist p
  have ht := centerBraidingTwist_induced p
  have hu := ht (𝟙_ (Center C))
  rw [twist_tensorUnit,Center.id_f,Category.id_comp] at hu
  have cmp := centerDrinfeld_naturality_to_unit s.centralUnit (𝟙 (𝟙_ C))
  erw [(doubleDual C).map_id,Category.comp_id,Category.id_comp] at cmp
  apply Center.ext
  apply (cancel_mono (p.iso.hom.app (𝟙_ C))).mp
  change (t.θ.hom.app s.centralUnit).f ≫ p.iso.hom.app (𝟙_ C) = 𝟙 _ ≫ _
  erw [Category.id_comp,← hu,← cmp,ht]
  exact (cmp.trans hu).symm

omit [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
private theorem translate_monodromy (s : TensorIdentityAut C) (b : J)
    (i : SimpleClass C) (occurs : B i b ≠ 0) {a : ℂ} (scalar : s.app i.rep = a • 𝟙 i.rep) :
    (doubleBraiding s.centralUnit b.rep).hom = a • 𝟙 _ := by
  let S := s.centralUnit
  let := s.isTensorInvertible_centralUnit.isEquivalence_tensorLeft
  let : Simple (S ⊗ b.rep) := simple_obj (tensorLeft S) b.rep
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding S b.rep).hom
  have eq : ((𝟙_ C) ◁ s.app b.rep.1 ≫ (λ_ b.rep.1).hom ≫ (ρ_ b.rep.1).inv) ≫
      (b.rep.2.β (𝟙_ C)).hom = c • 𝟙 ((𝟙_ C) ⊗ b.rep.1) :=
    congrArg Center.Hom.f hc.symm
  rw [HalfBraiding.β_unit_hom] at eq
  have act : s.app b.rep.1 = c • 𝟙 b.rep.1 := by
    simpa [Linear.comp_smul,Linear.smul_comp] using
      congrArg (fun g => (λ_ b.rep.1).inv ≫ g ≫ (λ_ b.rep.1).hom) eq
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero occurs)
  change i.rep ⟶ b.rep.1 at f
  have nat : f ≫ s.app b.rep.1 = s.app i.rep ≫ f := s.naturality f
  rw [act,scalar] at nat
  erw [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp] at nat
  rw [← smul_left_injective ℂ nf nat]
  exact hc.symm

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem translate_row (s : TensorIdentityAut C) (i : SimpleClass C)
    {a : ℂ} (scalar : s.app i.rep = a • 𝟙 i.rep) (b : J) (occurs : B i b ≠ 0) :
    ∃ y : J, (∀ j, B j y = B j b) ∧ twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) y =
      a * twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b := by
  let S := s.centralUnit
  let r := ribbonCenterOfSpherical ℂ p hs
  let := s.isTensorInvertible_centralUnit.isEquivalence_tensorLeft
  let : Simple (S ⊗ b.rep) := simple_obj (tensorLeft S) b.rep
  let y := SimpleClass.of (S ⊗ b.rep)
  let e : y.rep ≅ S ⊗ b.rep := SimpleClass.repOfIso _
  let u : y.rep.1 ≅ b.rep.1 := (Center.forget C).mapIso e ≪≫ λ_ b.rep.1
  refine ⟨y,fun j => (Linear.homCongr ℂ (Iso.refl j.rep) u).finrank_eq,?_⟩
  have twist : r.θ.hom.app (S ⊗ b.rep) = (a * twistScalar ℂ r b) • 𝟙 _ := by
    rw [r.tensor,show r.θ.hom.app S = 𝟙 _ from translate_unit_twist p hs s,
      ← twistScalar_smul_id ℂ r b,MonoidalCategory.tensorHom_def,
      show (doubleBraiding S b.rep).hom = _ from translate_monodromy s b i occurs scalar]
    simp [Linear.comp_smul,smul_smul,mul_comm,S]
  have nat := r.θ.hom.naturality e.hom
  change e.hom ≫ r.θ.hom.app (S ⊗ b.rep) = r.θ.hom.app y.rep ≫ e.hom at nat
  rw [twist,← twistScalar_smul_id ℂ r y] at nat
  change e.hom ≫ ((a * twistScalar ℂ r b) • 𝟙 (S ⊗ b.rep)) =
    (twistScalar ℂ r y • 𝟙 y.rep) ≫ e.hom at nat
  simp only [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp] at nat
  have ne : e.hom ≠ 0 := fun h => id_nonzero y.rep (by simpa [h] using e.hom_inv_id.symm)
  exact smul_left_injective ℂ ne nat.symm

omit [Fintype (SimpleClass C)] in
theorem spectrum_translate (s : TensorIdentityAut C) (i : SimpleClass C)
    {a : ℂ} (scalar : s.app i.rep = a • 𝟙 i.rep) {z : ℂ} (hz : z ∈ spectrum p hs i) :
    a * z ∈ spectrum p hs i := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  have occurs : B i b ≠ 0 := (Finset.mem_filter.mp hb).2
  obtain ⟨y,dim,eq⟩ := translate_row p hs s i scalar b occurs
  exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dim i).trans_ne occurs⟩,eq⟩

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem exists_scalar_of_grading {G : Type*} [Group G] (γ : FusionGrading ℂ C G)
    (χ : G →* ℂˣ) :
    ∃ s : TensorIdentityAut C, ∀ i : SimpleClass C, s.app i.rep = (χ (γ.degree i) : ℂ) • 𝟙 i.rep := by
  let ss := IsMultifusionCategory.semisimple (C := C) ℂ
  let δ : SemisimpleGrading ℂ C G := {
    degree := γ.degree
    mul_degree := fun i j l h => γ.mul_degree i j l ((fusion_coeff_ne_zero_iff ℂ i j l).mpr
      ((GrothendieckRing.composition_coeff_ne_zero_iff ℂ ss i j l).mp h)) }
  refine ⟨ofCharacter ℂ ss (χ.comp (δ.lift _)),fun i => ?_⟩
  rw [ofCharacter_app,MonoidHom.comp_apply]
  exact congrArg (fun g => (χ g : ℂ) • 𝟙 i.rep) (δ.lift_degree _ i)

private def binaryCharacter {G : Type*} [Group G] (two : Nat.card G = 2) : G →* ℂˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    by_cases a : g = 1
    · simp [a]
    by_cases b : h = 1
    · simp [b]
    have e : g = h⁻¹ := ((Nat.card_eq_two_iff' 1).mp two).unique a (inv_ne_one.mpr b)
    have gh : g*h = 1 := by rw [e,inv_mul_cancel]
    simp [gh,a,b]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem generator_nontrivial (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    (fusionUniversalGrading ℂ C).degree i ≠ 1 := by
  let γ := fusionUniversalGrading ℂ C
  have ord : orderOf (γ.degree (SimpleClass.of i.rep)) = 2 :=
    (orderOf_eq_card_of_zpowers_eq_top (gen.zpowers_degree ℂ)).trans two
  have ne : γ.degree i ≠ 1 := by
    intro eq
    simp [eq] at ord
  exact ne

omit [Fintype (SimpleClass (Center C))] in
theorem paired_row (i : SimpleClass C) (ne : (fusionUniversalGrading ℂ C).degree i ≠ 1)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) (b : J) (hb : B i b ≠ 0) :
    (∀ j, B j b ≠ 0 → (fusionUniversalGrading ℂ C).degree j ≠ 1) ∧
    ∃ y : J, (∀ j, B j y = B j b) ∧ twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) y =
      -twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b := by
  let γ := fusionUniversalGrading ℂ C
  obtain ⟨s,h⟩ := exists_scalar_of_grading γ (binaryCharacter two)
  have scalar : s.app i.rep = (-1 : ℂ) • 𝟙 i.rep := by
    rw [h]
    simp [binaryCharacter,γ,ne]
  constructor
  · intro j hj eq
    have one : s.app j.rep = (1 : ℂ) • 𝟙 j.rep := by
      rw [h]
      simp [binaryCharacter,γ,eq]
    let := s.isTensorInvertible_centralUnit.isEquivalence_tensorLeft
    let : Simple (s.centralUnit ⊗ b.rep) := simple_obj (tensorLeft s.centralUnit) b.rep
    have bad := smul_left_injective ℂ (id_nonzero (s.centralUnit ⊗ b.rep))
      ((translate_monodromy s b i hb scalar).symm.trans (translate_monodromy s b j hj one))
    norm_num at bad
  simpa only [neg_one_mul] using translate_row p hs s i scalar b hb

theorem spectrum_neg_of_degree (i : SimpleClass C) (ne : (fusionUniversalGrading ℂ C).degree i ≠ 1)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) {z : ℂ} (hz : z ∈ spectrum p hs i) :
    -z ∈ spectrum p hs i := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  have occurs : B i b ≠ 0 := (Finset.mem_filter.mp hb).2
  obtain ⟨y,dim,eq⟩ := (paired_row p hs i ne two b occurs).2
  exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dim i).trans_ne occurs⟩,eq⟩

theorem spectrum_neg (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) {z : ℂ} (hz : z ∈ spectrum p hs i) :
    -z ∈ spectrum p hs i := by
  exact spectrum_neg_of_degree p hs i (generator_nontrivial i gen two) two hz

theorem even_spectrum_of_degree (i : SimpleClass C) (ne : (fusionUniversalGrading ℂ C).degree i ≠ 1)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    Even (spectrum p hs i).card := by
  let U := spectrum p hs i
  have neg (z : ℂ) (hz : z ∈ U) := spectrum_neg_of_degree p hs i ne two hz
  have eq : (∏ z ∈ U, (-1:ℂ) * z) = ∏ z ∈ U, z := by
    exact Finset.prod_bij' (fun z _ => -z) (fun z _ => -z) neg neg
      (fun z _ => neg_neg z) (fun z _ => neg_neg z) (fun z _ => neg_one_mul z)
  have nz : (∏ z ∈ U, z) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact (twistScalar_isOfFinOrder ℂ _ j (Vafa.simpleTwist_isOfFinOrder ℂ _ j)).isUnit.ne_zero
  rw [Finset.prod_mul_distrib,Finset.prod_const] at eq
  have val := (mul_left_inj' nz).mp (eq.trans (one_mul _).symm)
  rcases Nat.even_or_odd U.card with e|e
  · exact e
  rw [e.neg_one_pow] at val
  norm_num at val

theorem even_spectrum (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    Even (spectrum p hs i).card :=
  even_spectrum_of_degree p hs i (generator_nontrivial i gen two) two

end CatLib.Frobenius.Tower
