/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:15:41 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Dichotomy
public import CatLib.FusionCategory.Grading.TambaraYamagamiFermion
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.Modular.PositiveInvertible

/-! # The common stabilizer gives a transparent boson -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

open FusionCenter BraidedCategory

theorem Small.integral (s : Small k C) : IsIntegralFusion (C := C) k := by
  let := SimpleClass.fintype k C
  have h (i : I) : ∃ m : ℤ, d i = m := by
    rcases s i with a|a
    · exact ⟨1,by simpa using a⟩
    · exact ⟨2,by simpa using a⟩
  choose m hm using h
  intro X
  refine ⟨∑ i, (Module.finrank k (i.rep ⟶ X) : ℤ) * m i,?_⟩
  rw [fusionFPDim_sum_simples]
  simp only [hm,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

variable [Fintype (SimpleClass C)]

/-- Every invertible centralizes every adjoint constituent. -/
theorem centralizes_entry {g i a : SimpleClass C} (hg : IsTensorInvertible g.rep)
    (aX : contains k i a) : Centralizes g.rep a.rep := by
  obtain ⟨f,hf⟩ := (fusion_coeff_dual_ne_zero_iff k i a).mp aX
  let := mono_of_nonzero_from_simple hf
  let := hg.isEquivalence_tensorLeft
  let : Mono (g.rep ◁ f) := (tensorLeft g.rep).map_mono f
  have test := projectivelyCentralizes_iff_centralizes_adjoint (k := k) g.rep i.rep
  refine Centralizes.of_mono_right ?_ f
  apply test.1.mp
  apply test.2.mpr
  let := (hg.pairing_isIso (g.repᘁ : C)).2
  let v := (asIso (η_ g.rep (g.repᘁ : C))).inv
  let := (tensorLeftAdjunction i.rep (i.repᘁ : C)).isRightAdjoint
  let : Mono (i.rep ◁ v) := (tensorLeft i.rep).map_mono v
  exact ((Centralizes.unit_left i.rep).symm.of_mono_right v).symm

theorem square_unit (s : Small k C) {g i a : SimpleClass C}
    (ha : ¬ IsTensorInvertible a.rep) (aX : contains k i a)
    (hg : IsTensorInvertible g.rep) (ng : g ≠ e) (gX : contains k i g) :
    Nonempty (g.rep ⊗ g.rep ≅ 𝟙_ C) := by
  let S := ClosedSimpleClasses.leftStabilizer k i.rep
  have fix : S.mem g := ⟨hg,(invertible_occurs_dual_iff k hg i).mp gX⟩
  have t := S.dual g fix
  have u := (invertible_occurs_dual_iff k t.1 i).mpr t.2
  have du : (B).dual (e) = e := by
    apply (B).basis.injective
    rw [← (B).anti_basis,show (B).basis (e) = 1 from fusionClassBasis_unit k,map_one,
      MulOpposite.unop_one]
  have dg : (B).dual g = g := by
    rcases triple s ha aX hg ng gX u with hu|hu|hu
    · exact (ng ((B).dual.injective (hu.trans du.symm))).elim
    · exact hu
    · exact (ha (hu ▸ (show IsTensorInvertible ((B).dual g).rep from t.1))).elim
  let := simple_rightDual k g.rep
  let iso : g.repᘁ ≅ g.rep := (SimpleClass.repOfIso (g.repᘁ : C)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep dg)
  let := (hg.pairing_isIso (g.repᘁ : C)).2
  exact ⟨whiskerLeftIso g.rep iso.symm ≪≫ (asIso (η_ g.rep (g.repᘁ : C))).symm⟩

section Complex
variable {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]

theorem twist_one (r : RibbonStructure D) {g a : SimpleClass D}
    (hg : IsTensorInvertible g.rep) (c : Centralizes g.rep a.rep)
    (u : g.rep ⊗ a.rep ≅ a.rep) : twistScalar ℂ r g = 1 := by
  let := hg.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ a.rep) := simple_obj (tensorLeft g.rep) a.rep
  have eq : r.θ.hom.app (g.rep ⊗ a.rep) = g.rep ◁ r.θ.hom.app a.rep := by
    apply (cancel_mono u.hom).mp
    erw [← show u.hom ≫ r.θ.hom.app a.rep =
        r.θ.hom.app (g.rep ⊗ a.rep) ≫ u.hom from r.θ.hom.naturality u.hom,
      ← twistScalar_smul_id ℂ r a, MonoidalLinear.whiskerLeft_smul,whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  change (doubleBraiding g.rep a.rep).hom = 𝟙 _ at c
  rw [r.tensor,c,Category.id_comp,← twistScalar_smul_id ℂ r g,MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp] at eq
  have ne : g.rep ◁ r.θ.hom.app a.rep ≠ 0 := by
    intro z
    exact id_nonzero (g.rep ⊗ a.rep) ((IsIso.hom_inv_id (g.rep ◁ r.θ.hom.app a.rep)).symm.trans
      ((congrArg (· ≫ inv (g.rep ◁ r.θ.hom.app a.rep)) z).trans Limits.zero_comp))
  exact smul_left_injective ℂ ne (eq.trans (one_smul ℂ _).symm)

/-- No self-duality assumption is needed. Outside the nilpotent case a
transparent boson of order two fixes every simple of dimension two. -/
theorem common_boson (s : Small ℂ D) (hn : ¬ IsNilpotentFusion D) :
    ∃ g : SimpleClass D, IsTensorInvertible g.rep ∧ g ≠ fusionUnitClass ℂ ∧
      Nonempty (g.rep ⊗ g.rep ≅ 𝟙_ D) ∧ (β_ g.rep g.rep).hom = 𝟙 _ ∧
      braidedCentralizer (⊤ : ObjectProperty D) g.rep ∧
      ∀ j : SimpleClass D, ¬ IsTensorInvertible j.rep → Nonempty (g.rep ⊗ j.rep ≅ j.rep) := by
  let := SimpleClass.fintype ℂ D
  obtain ⟨i,a,g,_,ha,aX,hg,ng,gX,fix⟩ := common_stabilizer s hn
  have f (j : SimpleClass D) (hj : ¬ IsTensorInvertible j.rep) :=
    (invertible_occurs_dual_iff ℂ hg j).mp (fix j hj)
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (s.integral.isWeaklyIntegral ℂ))
  have t := twist_one r hg (centralizes_entry hg aX) (f a ha).some
  refine ⟨g,hg,ng,square_unit s ha aX hg ng gX,?_,?_,f⟩
  · rw [pos.self_braiding_eq_twist g (fusionFPDim_rep_of_invertible ℂ g hg),t,one_smul]
  · apply (transparent_iff_simple ℂ _).mpr
    intro j
    by_cases hj : IsTensorInvertible j.rep
    · exact (centralizes_entry hj gX).symm
    · exact centralizes_of_twist_one_of_fixes r
        (by rw [← twistScalar_smul_id ℂ r g,t,one_smul]; rfl) (f j hj).some

end Complex

end CatLib.DegreeTwo
