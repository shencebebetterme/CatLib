/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:55:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumField
public import CatLib.FusionCategory.Center.GaloisVacuumRingUnit

/-! # A Galois vacuum in the center of an adjoint stage -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ


def stageCat (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (n : ℕ) : ClosedSimpleClasses ℂ C :=
  ClosedSimpleClasses.generated ℂ (BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ) n)

theorem stageCat_mem (n : ℕ) : {i | (stageCat C n).mem i} = T n :=
  Set.Subset.antisymm ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
    (fun _ hi => BasedRingData.Generated.of_mem hi)

def Vacuum (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C) (σ : A)
    (u : SimpleClass (Center S.Category)) : Prop :=
  let := SimpleClass.fintype ℂ S.Category
  let q := p.restrict S.property.ι
  HasTransferCharacter q u.rep (σ.toRingEquiv.toRingHom.comp (pivotalCharacter q)) ∧
    IsUnit (GrothendieckRing.of u.rep) ∧
    ∀ χ : GrothendieckRing S.Category →+* ℂ,
      χ (GrothendieckRing.of u.rep.1) = dualCodegree χ / σ (dualCodegree χ)

theorem stage_vacuum (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (n : ℕ) (σ : A) :
    ∃ u : SimpleClass (Center (stageCat C n).Category), Vacuum (stageCat C n) p σ u ∧
      (∑ i : I, (localRow (stageCat C n) u i : ℂ) * pivotalDimension ℂ p i.rep) =
        D s / σ (D s) := by
  let S := stageCat C n
  let := SimpleClass.fintype ℂ S.Category
  let := fusionCategory_center ℂ S.Category
  let := SimpleClass.fintype ℂ (Center S.Category)
  let q := p.restrict S.property.ι
  have sphere : q.IsSpherical := hs.restrict S.property.ι
  obtain ⟨u,tr,unit,col⟩ := exists_galois_dualCodegree_unit q sphere σ.toRingEquiv
  refine ⟨u.1,⟨tr,unit,col⟩,?_⟩
  have cd : dualCodegree (pivotalCharacter q) = weight C n (e₀) := by
    rw [← stage_dimension S n (stageCat_mem n),S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ),
      intrinsic_eq_spherical _ q sphere]
    exact dualCodegree_conjugate_pivotal q sphere (RingEquiv.refl ℂ)
  have ev := col (pivotalCharacter q)
  rw [pivotalCharacter_of,cd,subcategory_dimension] at ev
  rw [index_weight s (e₀) n]
  have nz : (orbitIndex (B) (e₀) n : ℂ) ≠ 0 := left_ne_zero_of_mul
    ((index_weight s (e₀) n).symm.trans_ne (categoricalDimOfIso_ne_zero ℂ s))
  rw [map_mul,map_natCast,mul_div_mul_left _ _ nz]
  exact (pivotalDimension_sum_simples ℂ p _).symm.trans ev

theorem moved_constituent (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
    (hs : p.IsSpherical) (u : SimpleClass (Center S.Category)) (σ : A)
    (mv : σ (∑ i : I, (localRow S u i : ℂ) * pivotalDimension ℂ p i.rep) ≠
      ∑ i : I, (localRow S u i : ℂ) * pivotalDimension ℂ p i.rep) :
    ∃ a : I, S.mem a ∧ localRow S u a ≠ 0 ∧ σ (d a) ≠ d a := by
  by_contra! fixed
  apply mv
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  by_cases zero : localRow S u i = 0
  · simp [zero]
  have nz : 0 < Module.finrank ℂ (i.rep ⟶ S.property.ι.obj u.rep.1) := Nat.pos_of_ne_zero zero
  have hom : ∃ f : i.rep ⟶ S.property.ι.obj u.rep.1, f ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp nz
  have mem : S.mem i := u.rep.1.property i hom
  have e := fixed i mem zero
  rw [map_mul,map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with h|h <;> simp [h,e]

end CatLib.Frobenius.Tower.OrbitDegree
