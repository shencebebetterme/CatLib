/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:41:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointDivisibility
public import CatLib.FusionCategory.Grading.ImageConstituents
public import CatLib.FusionCategory.Dimension.GlobalLagrange

/-! # Local descent for a single simple object

The initial subcategory only needs to contain X ⊗ Xᘁ. The orbit being
refined need not lie inside the subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ

theorem closed_labels (S : ClosedSimpleClasses ℂ C) : (B).IsClosedSupport {i | S.mem i} where
  unit := by
    intro i h
    by_cases he : i = fusionUnitClass ℂ
    · exact he.symm ▸ S.unit
    change (fusionClassBasis ℂ).repr (1 : fusionMatrixAlgebra (C := C) ℂ) i ≠ 0 at h
    rw [← fusionClassBasis_unit,Module.Basis.repr_self,Finsupp.single_eq_of_ne he] at h
    exact (h rfl).elim
  dual := fun {i} => S.dual i
  mul := by
    intro i j l hi hj h
    apply S.mul i j l hi hj
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ i * fusionClassBasis ℂ j) l ≠ 0 at h
    rw [fusionClassBasis_mul_coeff] at h
    exact fun z => h (by simp [z])

theorem orbit_multiple (U : Set (SimpleClass C)) (cl : (B).IsClosedSupport U)
    (x : SimpleClass C) (n : ℕ)
    (stop : adjointSubcategory^[n] (simpleSupport U) ≤ IsSumOfTensorUnits) :
    ∃ m : ℕ, mass (simpleDimension C) (orbit (B) U x) = (m : ℂ) * simpleDimension C x ^ 2 := by
  have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  induction n generalizing U with
  | zero =>
    have singleton : Finset.univ.filter (· ∈ orbit (B) U x) = {x} := by
      ext y
      rw [Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ _)]
      constructor
      · rintro ⟨a,ha,e⟩
        have unit := (simpleSupport_unit_iff ℂ a.rep).mpr (stop a.rep ((simpleSupport.rep_iff U a).mpr ha))
        have eq : a = fusionUnitClass ℂ := (simpleSupport.rep_iff _ a).mp unit
        rw [eq] at e
        exact ((B).occurs_unit_left (fusionClassBasis_unit ℂ) _ _).mp e |>.symm
      rintro rfl
      exact self_mem (B) hu cl _
    exact ⟨1,by rw [mass,singleton,Finset.sum_singleton,Nat.cast_one,one_mul]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply,adjointSubcategory_support ℂ] at stop
    obtain ⟨k,h⟩ := refine_mass (signed_weights C) hu cl x
    obtain ⟨l,g⟩ := ih _ (closed_ad (B) U) stop
    exact ⟨k*l,by rw [h,g,Nat.cast_mul,mul_assoc]⟩

variable (S : ClosedSimpleClasses ℂ C)

theorem local_orbit_eq (x : SimpleClass C) (hx : S.property (x.rep ⊗ x.repᘁ)) :
    S.categoricalDim = mass (simpleDimension C) (orbit (B) {i | S.mem i} x) := by
  rw [← local_mass (signed_weights C) (simpleDimension_dual C) (closed_labels S) x
    (fun a h => hx a ((fusion_coeff_dual_ne_zero_iff ℂ x a).mp h))]
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [S.categoricalDim_eq_sum s,mass]
  simp_rw [norm_eq C s]
  exact (Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)
    (fun i => simpleDimension C i ^ 2)).symm

/-- This works even for X outside S and with no nilpotence assumption on C. -/
theorem subcategory_multiple (nil : IsNilpotentFusion S.Category)
    (X : C) [Simple X] (hx : S.property (X ⊗ Xᘁ)) (u : X ≅ (doubleDual C).obj X) :
    ∃ m : ℕ, S.categoricalDim = (m : ℂ) * squaredNormOfIso ℂ u := by
  let F := S.property.ι
  obtain ⟨n,stop⟩ := (TensorConstituents.ofFunctor ℂ F).adjoint_tower nil
  rw [TensorConstituents.image_top_eq] at stop
  have sub : S.property ≤ F.essImage := fun Y h => ⟨⟨Y,h⟩,⟨Iso.refl _⟩⟩
  let x := SimpleClass.of X
  let e : x.rep ≅ X := SimpleClass.repOfIso X
  have h : S.property (x.rep ⊗ x.repᘁ) := S.isTensor.of_iso (e.symm ⊗ᵢ dualIso e) hx
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [local_orbit_eq S x h,← squaredNormOfIso_congr ℂ e (s x) u,norm_eq C s]
  exact orbit_multiple _ (closed_labels S) x n (((adjointSubcategory_mono.iterate n) sub).trans stop)

end CatLib.Frobenius.Tower
