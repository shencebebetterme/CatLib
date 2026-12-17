/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import CatLib.FusionCategory.Center.FormalCodegreeTrace
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # The endomorphism algebra of the induced unit

The pivotal transfer operators form a basis. Their trace pairing pairs
each simple with its dual, scaled by the pivotal dimension of the induced
unit. In the commutative case this proves multiplicity one in every rank.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
namespace CatLib.InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Transfer multiplication followed by the pivotal trace recovers the
duality pairing on the simple basis, times the dimension of I(1). -/
theorem transferPairing (p : PivotalStructure C) (i j : SimpleClass C) :
    let Z := centralInductionObj ℂ (𝟙_ C)
    underlyingPivotalTrace ℂ p Z (transferEnd ℂ p j.rep ≫ transferEnd ℂ p i.rep) =
      if i = fusionDualClass ℂ j then pivotalDimension ℂ p Z.1 else 0 := by
  intro Z
  let tr := underlyingPivotalTrace ℂ p Z
  let D := pivotalDimension ℂ p Z.1
  let u := fusionUnitClass (C := C) ℂ
  have on (l : SimpleClass C) : tr (transferEnd ℂ p l.rep) = if l = u then D else 0 := by
    split_ifs with hl
    · subst l
      rw [show transferEnd ℂ p u.rep = 𝟙 _ from transferEnd_unit_rep p]
      change quantumDimension ℂ (𝟙 Z.1 ≫ p.iso.hom.app Z.1) = _
      rw [Category.id_comp]
      rfl
    · exact transferEnd_trace_nonunit ℂ p l hl
  have mult : fusionMultiplicity ℂ i.rep j.rep u.rep = if i = fusionDualClass ℂ j then 1 else 0 := by
    exact_mod_cast fusionMultiplicity_unit ℂ i j
  change tr _ = _
  rw [transferEnd_fusion, map_sum]
  simp only [map_nsmul, on, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mult]
  split_ifs <;> simp [D]

/-- The complex span of the simple transfer operators is the full
endomorphism algebra of the induced unit. -/
def transferBasis (p : PivotalStructure C) :
    Module.Basis (SimpleClass C) ℂ (centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C)) := by
  let Z := centralInductionObj ℂ (𝟙_ C)
  let T (i : SimpleClass C) := transferEnd ℂ p i.rep
  have li : LinearIndependent ℂ T := by
    apply Fintype.linearIndependent_iff.mpr
    intro f eq j
    let tr := underlyingPivotalTrace ℂ p Z
    let k := fusionDualClass ℂ j
    have z := congrArg (fun x : Z ⟶ Z => tr (T k ≫ x)) eq
    simp only [comp_zero, map_zero, Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul] at z
    have pair (a : SimpleClass C) : tr (T k ≫ T a) =
        if a = j then pivotalDimension ℂ p Z.1 else 0 := by
      simpa only [k, fusionDualClass_involutive ℂ j] using transferPairing p a k
    simp only [pair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at z
    have nonzero : pivotalDimension ℂ p Z.1 ≠ 0 := fun h => by
      have hp := inductionEnd_unit_dimension_pos (C := C) p
      change 0 < (pivotalDimension ℂ p Z.1).re at hp
      simp [h] at hp
    exact (mul_eq_zero.mp z).resolve_right nonzero
  exact basisOfLinearIndependentOfCardEqFinrank' T li (inducedUnit_end_finrank (C := C)).symm

@[simp] theorem transferBasis_apply (p : PivotalStructure C) (i : SimpleClass C) :
    transferBasis p i = transferEnd ℂ p i.rep := by simp [transferBasis]

/-- If all fusion multiplicities are commutative, endomorphisms of I(1)
commute. -/
theorem endomorphisms_commute (p : PivotalStructure C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep)
    (f g : centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C)) : f ≫ g = g ≫ f := by
  let B := transferBasis p
  have generators (i j : SimpleClass C) : B i ≫ B j = B j ≫ B i := by
    simp only [B, transferBasis_apply, transferEnd_fusion]
    exact Finset.sum_congr rfl fun l _ => congrArg (· • transferEnd ℂ p l.rep) (comm j i l)
  have gen (i : SimpleClass C) (t : centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C)) :
      B i ≫ t = t ≫ B i := by
    rw [← B.sum_repr t]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp, generators i]
  rw [← B.sum_repr f]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp, gen]


section Multiplicities
variable {A : Type*} [Category* A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
  [RigidCategory A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]

/-- A semisimple object with commutative endomorphism algebra contains
each simple with multiplicity at most one. -/
theorem multiplicity_le_one_of_commuting_endomorphisms (U S : A) [Simple S]
    (comm : ∀ f g : U ⟶ U, f ≫ g = g ≫ f) : Module.finrank ℂ (S ⟶ U) ≤ 1 := by
  rw [simple_hom_finrank_swap ℂ S U]
  apply finrank_le_one_iff.mpr
  by_cases existsMap : ∃ f : U ⟶ S, f ≠ 0
  · obtain ⟨f, hf⟩ := existsMap
    let := epi_of_nonzero_to_simple hf
    let := (IsMultifusionCategory.semisimple (k := ℂ) U).isSplitEpi f
    let s := section_ f
    have sf : s ≫ f = 𝟙 S := IsSplitEpi.id f
    refine ⟨f, fun g => ?_⟩
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (s ≫ g)
    have test := (comm (f ≫ s) (g ≫ s)) =≫ f
    have eq : f ≫ s ≫ g = g := by simpa only [Category.assoc, sf, Category.comp_id, Category.id_comp] using test
    refine ⟨c, ?_⟩
    rwa [← hc, Linear.comp_smul, Category.comp_id] at eq
  · push Not at existsMap
    exact ⟨0, fun g => ⟨0, by simp [existsMap g]⟩⟩
end Multiplicities

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- For a commutative fusion ring of any rank, I(1) is multiplicity-free
and has exactly as many simple summands as there are base simples. -/
theorem multiplicities (p : PivotalStructure C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) :
    (inducedUnitSupport (C := C)).card = Fintype.card (SimpleClass C) ∧
    ∀ b : SimpleClass (Center C), Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) =
      if b ∈ inducedUnitSupport then 1 else 0 := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let m (b : SimpleClass (Center C)) := Module.finrank ℂ (b.rep ⟶ U)
  have bound (b) : m b ≤ 1 := multiplicity_le_one_of_commuting_endomorphisms U b.rep (endomorphisms_commute p comm)
  have val (b : SimpleClass (Center C)) : m b = if b ∈ inducedUnitSupport then 1 else 0 := by
    by_cases h : m b = 0
    · have hb : b ∉ inducedUnitSupport := fun hb => (Finset.mem_filter.mp hb).2 h
      simp [hb, h]
    · have hb : b ∈ inducedUnitSupport := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp only [hb, ite_true]
      have := bound b
      omega
  have gram := hom_finrank_map_eq_sum_simples ℂ (𝟭 (Center C)) U U
  change Module.finrank ℂ (U ⟶ U) = ∑ b : SimpleClass (Center C), m b * Module.finrank ℂ (U ⟶ b.rep) at gram
  simp_rw [← simple_hom_finrank_swap ℂ _ U] at gram
  have total : ∑ b, m b * m b = Fintype.card (SimpleClass C) :=
    gram.symm.trans (inducedUnit_end_finrank (C := C))
  refine ⟨?_, val⟩
  simp_rw [val] at total
  simpa [ite_mul, Finset.sum_boole] using total

end CatLib.InducedUnit
