/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:33:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferCoordinates
public import CatLib.FusionCategory.Dimension.RepresentationCodegree

/-! # Formal codegrees on the support of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "U" => centralInductionObj ℂ (𝟙_ C)
variable (p : PivotalStructure C)
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting


/-- A nonzero vector generates the full multiplicity space.
Postcomposition by the transfer basis suffices to reach every vector. -/
theorem transfer_irreducible (Z : Center C) [Simple Z] :
    IsIrreducibleFusionRepresentation (transferRepresentation p Z) := by
  intro W hw
  by_cases z : W = ⊥
  · exact Or.inl z
  obtain ⟨s,ws,ns⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨t,st⟩ := simple_map_retract (IsMultifusionCategory.semisimple (k := ℂ) U) ns
  refine Or.inr (eq_top_iff.mpr (fun y _ => ?_))
  have closed (a : U ⟶ U) : s ≫ a ∈ W := by
    rw [← (transferBasis p).sum_repr a,Preadditive.comp_sum]
    apply Submodule.sum_mem
    intro i _
    rw [Linear.comp_smul,transferBasis_apply,← transferRepresentation_of]
    exact W.smul_mem _ (hw i s ws)
  simpa only [← Category.assoc,st,Category.id_comp] using closed (t ≫ y)

theorem transfer_codegree (hs : p.IsSpherical) (Z : Center C) [Simple Z]
    [Nontrivial (Z ⟶ U)] : representationCodegree (transferRepresentation p Z) =
      centralSchurValue p Z := by
  obtain ⟨s,ns⟩ := exists_ne (0 : Z ⟶ U)
  obtain ⟨t,st⟩ := simple_map_retract (IsMultifusionCategory.semisimple (k := ℂ) U) ns
  have h := representationSchur_eq_codegree_smul p hs _ (transfer_irreducible p Z)
  have e := LinearMap.congr_fun h s
  have tr (X : C) : LinearMap.trace ℂ (Z ⟶ U)
      (transferRepresentation p Z (of X)) = multiplicityTrace Z (transferEnd ℂ p X) := by
    have w : transferRepresentation p Z (of X) = Linear.rightComp ℂ Z (transferEnd ℂ p X) :=
      LinearMap.ext (fun a => transferRepresentation_of p Z X a)
    rw [w]
    rfl
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.one_apply,
    transferRepresentation_of,tr] at e
  have v := transferSchur_action p hs Z s t st s
  simp only [transferSchurElement,Preadditive.comp_sum,Linear.comp_smul] at v
  exact smul_left_injective ℂ ns (e.symm.trans v)

variable [Fintype (SimpleClass (Center C))]

theorem support_nontrivial (b : L) (hb : b ∈ inducedUnitSupport) : Nontrivial (b.rep ⟶ U) :=
  Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero (mem_filter.mp hb).2)

/-- Each nonzero irreducible representation occurs on exactly one
multiplicity space, up to linear equivalence intertwining all objects. -/
theorem unique_transfer {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∃! b : L, b ∈ inducedUnitSupport ∧ ∃ e : (b.rep ⟶ U) ≃ₗ[ℂ] V,
      ∀ X s, e (s ≫ transferEnd ℂ p X) = ρ (of X) (e s) := by
  obtain ⟨Z,sZ,e,he⟩ := irreducible_equiv_transfer p ρ irr
  let b := SimpleClass.of Z
  let d := (Linear.homCongr ℂ (SimpleClass.repOfIso Z) (Iso.refl (U))).trans e
  have act (X : C) (s : b.rep ⟶ U) : d (s ≫ transferEnd ℂ p X) = ρ (of X) (d s) := by
    simp only [d,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_hom,Category.comp_id,
      ← Category.assoc,he]
  obtain ⟨v,nv⟩ := exists_ne (0 : V)
  let s := d.symm v
  have ns : s ≠ 0 := (d.symm.map_ne_zero_iff).mpr nv
  have hb : b ∈ inducedUnitSupport := mem_filter.mpr ⟨mem_univ _,
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s,ns⟩).ne'⟩
  refine ⟨b,⟨hb,d,act⟩,?_⟩
  rintro c ⟨_,a,ha⟩
  let φ := d.trans a.symm
  have comm (f : U ⟶ U) : φ (s ≫ f) = φ s ≫ f := by
    apply a.injective
    simp only [φ,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rw [← (transferBasis p).sum_repr f]
    simp only [Preadditive.comp_sum,Linear.comp_smul,map_sum,map_smul,transferBasis_apply,
      act,ha,LinearEquiv.apply_symm_apply]
  obtain ⟨t,st⟩ := simple_map_retract (IsMultifusionCategory.semisimple (k:=ℂ) U) ns
  have nz : φ s ≫ t ≠ 0 := by
    intro zero
    have w := comm (t ≫ s)
    rw [← Category.assoc,st,Category.id_comp,← Category.assoc,zero,Limits.zero_comp] at w
    exact ns (φ.map_eq_zero_iff.mp w)
  let := isIso_of_hom_simple nz
  exact c.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨asIso (φ s ≫ t)⟩).trans b.of_rep)

/-- The product of the dimension of a representation and the inverse
formal codegree is its contribution to the trace of the unit. -/
theorem support_trace (hs : p.IsSpherical) :
    (∑ b ∈ inducedUnitSupport (C:=C),
      (Module.finrank ℂ (b.rep ⟶ U) : ℂ) *
      ((∑ i : I, pivotalDimension ℂ p i.rep ^ 2) /
        representationCodegree (transferRepresentation p b.rep))) =
      ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 := by
  have a := trace_by_support p hs (𝟙 (U))
  have val : underlyingPivotalTrace ℂ p U (𝟙 _) = ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 := by
    change (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
      (leftQuantumTrace (𝟙 _ ≫ p.iso.hom.app (inductionEnd (𝟙_ C)))) = _
    rw [Category.id_comp]
    exact induction_unit_sum_sq p hs
  rw [val] at a
  refine Eq.trans ?_ a.symm
  apply sum_congr rfl
  intro b hb
  let := support_nontrivial b hb
  have rt : Linear.rightComp ℂ b.rep (𝟙 (U)) = (1 : Module.End ℂ (b.rep ⟶ U)) :=
    LinearMap.ext (fun x => Category.comp_id x)
  rw [rt,LinearMap.trace_one,transfer_codegree p hs,centralSchurValue,
    div_div_eq_mul_div,mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero p hs),mul_comm]

end CatLib.InducedUnit
