/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:15:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteObstruction
public import CatLib.FusionCategory.Frobenius.CenterOrbitTest

/-! # Simple central objects of fusion subcategories

Compute their restrictions directly in the ambient category. The
categorical index transports the class equation. At every positive
stage of the tower the grading order may be retained as a factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable (S : ClosedSimpleClasses ℂ C)

def localRow (b : SimpleClass (Center S.Category)) (i : I) : ℕ :=
  Module.finrank ℂ (i.rep ⟶ S.property.ι.obj b.rep.1)

variable (p : PivotalStructure C) (hs : p.IsSpherical)

theorem subcategory_dimension (X : S.Category) :
    pivotalDimension ℂ (p.restrict S.property.ι) X =
      pivotalDimension ℂ p (S.property.ι.obj X) := by
  let G := S.property.ι
  let q := p.restrict G
  have e := p.restrict_leftTrace G (𝟙 X)
  rw [G.map_id,PivotalStructure.leftTrace_id,PivotalStructure.leftTrace_id] at e
  have dim : ((q.dim X).asHom) = pivotalDimension ℂ q X • 𝟙 (𝟙_ S.Category) :=
    quantumDimension_asHom ℂ (q.iso.hom.app X)
  rw [dim,G.map_smul,G.map_id,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul] at e
  have eq : (p.dim (G.obj X)).asHom = pivotalDimension ℂ q X • 𝟙 (𝟙_ C) := by simpa using e
  let := FusionCategory.simpleUnit (C := C) ℂ
  apply smul_left_injective ℂ (id_nonzero (𝟙_ C))
  exact eq.symm.trans (quantumDimension_asHom ℂ (p.iso.hom.app (G.obj X)))

theorem stage_dimension (n : ℕ) (stage : {i | S.mem i} = (B).upperCentralSeries n) :
    S.categoricalDim = weight C n (fusionUnitClass ℂ) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [S.categoricalDim_eq_sum s,weight,mass,unit_piece,← stage]
  simp_rw [norm_eq C s]
  exact (sum_subtype _ (by simp : ∀ i, i ∈ univ.filter S.mem ↔ S.mem i) (fun i => d i ^ 2)).symm


/-- An available integer factor in the subcategory index. -/
def IndexFactor (m : ℕ) : Prop :=
  m = 1 ∨ ∃ n, m = g ∧ {i | S.mem i} = (B).upperCentralSeries (n+1)

theorem index_factor (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {m : ℕ} (factor : IndexFactor S m) :
    (m : ℂ) ≠ 0 ∧ IsIntegral ℤ (categoricalDimOfIso ℂ s / (m * S.categoricalDim)) := by
  rcases factor with rfl | ⟨n,rfl,stage⟩
  · rw [Nat.cast_one,one_mul]
    exact ⟨one_ne_zero,S.globalIndex_isIntegral s⟩
  obtain ⟨k,hk⟩ := graded_mass s (fusionUnitClass ℂ) n
  rw [← stage_dimension S _ stage,mul_left_comm] at hk
  have nz : (g : ℂ)*S.categoricalDim ≠ 0 :=
    right_ne_zero_of_mul (hk.symm.trans_ne (categoricalDimOfIso_ne_zero ℂ s))
  rw [hk,mul_div_cancel_right₀ _ nz]
  exact ⟨left_ne_zero_of_mul nz,isIntegral_natCast _⟩

include hs in
theorem local_class (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {m : ℕ} (factor : IndexFactor S m) (b : SimpleClass (Center S.Category)) :
    let z := (m : ℂ) * ∑ i : I, (localRow S b i : ℂ) * pivotalDimension ℂ p i.rep
    z ≠ 0 ∧ IsIntegral ℤ (categoricalDimOfIso ℂ s / z) := by
  let := SimpleClass.fintype ℂ S.Category
  let G := S.property.ι
  let q := p.restrict G
  have sphere : q.IsSpherical := hs.restrict G
  obtain ⟨nm,idx⟩ := index_factor S s factor
  have eq : (∑ i : I, (localRow S b i : ℂ) * pivotalDimension ℂ p i.rep) =
      pivotalDimension ℂ q b.rep.1 :=
    (pivotalDimension_sum_simples ℂ p _).symm.trans (subcategory_dimension S p _).symm
  have nz : pivotalDimension ℂ q b.rep.1 ≠ 0 := by
    let := fusionCategory_center ℂ S.Category
    rw [← centerDimension_eq_pivotalDimension q (ribbonCenterOfSpherical ℂ q sphere)
      (centerBraidingTwist_induced q)]
    exact ribbonDimension_ne_zero _ b
  have sd := S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)
  have nd := sd.trans_ne (categoricalDimOfIso_ne_zero ℂ _)
  have localDiv : IsIntegral ℤ (S.categoricalDim / pivotalDimension ℂ q b.rep.1) := by
    rw [sd,intrinsic_eq_spherical _ q sphere]
    exact sphericalClass_divisibility ℂ q sphere b.rep
  dsimp only
  rw [eq]
  refine ⟨mul_ne_zero nm nz,?_⟩
  convert idx.mul localDiv using 1
  field_simp

end CatLib.Frobenius.Tower
