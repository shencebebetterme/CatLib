/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:20:48 +08:00
-/
module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Grading.RankOneComponents
public import CatLib.FusionCategory.Center.PrimePowerClassEquation
public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Prime-power dimension and the universal grading (EGNO 9.14.1)

If the universal grading were trivial, the square-class grading would make
all simple dimensions integers and the scalar grading of every tensor
automorphism would be trivial. The prime-power class equation supplies a
second lift of the tensor unit to the center, contradicting the latter
consequence. A nontrivial universal group then has a cyclic quotient of
order p.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Module FusionCenter
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "U" => fusionUniversalGradingGroup k C
local notation "B" => fusionBasedRingData (C := C) k

/-- For trivial universal group every grading puts every simple in degree one. -/
theorem degree_eq_one_of_subsingleton [Subsingleton U] {G : Type*} [Group G]
    (d : FusionGrading k C G) (i : SimpleClass C) : d.degree i = 1 := by
  obtain ⟨f,h,_⟩ := fusionUniversalGrading_lift k C d
  rw [← h,Subsingleton.elim ((fusionUniversalGrading k C).degree i) 1,map_one]

/-- Trivial universal grading of a weakly integral fusion category forces
all simple dimensions to be positive integers. -/
theorem simple_fpDim_nat_of_subsingleton [Subsingleton U] (hw : IsWeaklyIntegralFusion (C := C) k)
    (i : SimpleClass C) : ∃ m : ℕ, 0 < m ∧ fusionFPDim k i.rep = (m : ℝ) := by
  obtain ⟨z,hz⟩ := hw
  obtain ⟨D⟩ := (B).exists_dimension_grading (fusionBasedRingData_isFusion k).2
    ⟨z,(fusionGlobalFPDim_eq_basedRing k).symm.trans hz⟩
  obtain ⟨m,pos,eq⟩ := D.multiple i
  rw [degree_eq_one_of_subsingleton k C D.grading,D.neutral,Nat.cast_one,Real.sqrt_one,mul_one] at eq
  refine ⟨m,pos,?_⟩
  rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  exact eq

/-- A trivial universal grading leaves only the trivial monoidal
automorphism of the identity. -/
theorem identityAut_eq_one_of_subsingleton [Subsingleton U] (t : TensorIdentityAut C) : t = 1 := by
  let d : FusionGrading k C kˣ := ⟨t.simpleScalar k, fun i j l c => by
    obtain ⟨f,nz⟩ := (fusion_coeff_ne_zero_iff k i j l).mp c
    exact t.simpleScalar_tensor k i j l nz⟩
  apply TensorIdentityAut.ext
  have eq : t.val.asIso.hom = (1 : TensorIdentityAut C).val.asIso.hom := by
    apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := k))
    intro i
    change t.app i.rep = (1 : TensorIdentityAut C).app i.rep
    rw [t.simpleScalar_spec k]
    have hi : t.simpleScalar k i = 1 := degree_eq_one_of_subsingleton k C d i
    simp [hi,TensorIdentityAut.one_app]
  exact fun X => NatTrans.congr_app eq X

/-- The categorical class-equation argument over the standing field.
The spherical structure only needs to agree with natural-valued simple
FP dimensions when such an integer is supplied. -/
theorem exists_prime_grading_of_spherical [CharZero k] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ))
    (s : PivotalStructure C) (hs : s.IsSpherical)
    (agree : ∀ (i : SimpleClass C) (d : ℕ), fusionFPDim k i.rep = (d : ℝ) →
      pivotalDimension k s i.rep = (d : k)) :
    ∃ q : FusionGrading k C (Multiplicative (ZMod p)), Function.Surjective q.degree := by
  have hB := (fusionGlobalFPDim_eq_basedRing (C := C) k).symm.trans dim
  cases subsingleton_or_nontrivial U
  case inr =>
    exact (B).exists_prime_grading (fusionUniversalGrading k C) (fusionBasedRingData_isFusion k).2
      (fusionUniversalGrading_faithful k C) hp hB
  case inl =>
    exfalso
    have weak : IsWeaklyIntegralFusion (C := C) k := ⟨(p^n : ℕ), by exact_mod_cast dim⟩
    choose d _ hd using simple_fpDim_nat_of_subsingleton k C weak
    let w (X : C) := ∑ i, finrank k ((SimpleClass.rep i) ⟶ X) * d i
    have pivot (X : C) : pivotalDimension k s X = (w X : k) := by
      rw [pivotalDimension_sum_simples]
      simp [w,fun i => agree i _ (hd i)]
    have fp (X : C) : fusionFPDim k X = (w X : ℝ) := by rw [fusionFPDim_sum_simples]; simp [w,hd]
    have size : ∑ i, d i ^ 2 = p ^ n := by
      rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))] at dim
      simp only [Equiv.refl_apply, hd] at dim
      exact_mod_cast dim
    have global : ∑ i : SimpleClass C, pivotalDimension k s i.rep ^ 2 = ((p^n : ℕ) : k) := by
      simp only [fun i => agree i _ (hd i)]
      exact_mod_cast size
    let := FusionCategory.center k C
    let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
    let := Fintype.ofFinite (SimpleClass (Center C))
    obtain ⟨b,ne,mult,dimOne⟩ := exists_central_dimension_one k s hs hp hn global (fun b _ => ⟨_,pivot b.rep.1⟩)
    have wo : w b.rep.1 = 1 := by rw [pivot] at dimOne; exact_mod_cast dimOne
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero mult)
    let := mono_of_nonzero_from_simple nz
    let := FusionCategory.projective k (𝟙_ C)
    let := injective_of_projective (𝟙_ C)
    let : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) f,Injective.comp_factorThru _ _⟩
    let r := retraction f
    let := isIso_of_epi_of_fusionFPDim k r (by rw [fp b.rep.1,wo,Nat.cast_one,fusionFPDim_unit])
    obtain ⟨t,⟨e⟩⟩ := TensorIdentityAut.exists_centralUnit b.rep (asIso r)
    rw [identityAut_eq_one_of_subsingleton k C t] at e
    apply ne
    simpa only [SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨e ≪≫ TensorIdentityAut.centralUnitOneIso ≪≫
        (fusionUnitClassRepIso (C := Center C) k).symm⟩

end CatLib.FusionGrading

