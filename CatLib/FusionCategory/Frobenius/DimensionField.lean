/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:07:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActorSpan
public import CatLib.NumberTheory.FiniteProductSpan

/-! # Dimension fields and an index-prime fixed-field test -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)

open IntermediateField

def fixedBy (σ : ℂ ≃ₐ[ℚ] ℂ) : IntermediateField ℚ ℂ where
  carrier := {z | σ z = z}
  add_mem' := fun {x y} hx hy => (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := fun {x y} hx hy => (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  one_mem' := map_one σ
  zero_mem' := map_zero σ
  inv_mem' := fun {x} hx => (map_inv₀ σ x).trans (congrArg Inv.inv hx)
  algebraMap_mem' := fun r => σ.commutes r

theorem two_fixed {H : IntermediateField ℚ ℂ} [FiniteDimensional ℚ H]
    (two : finrank ℚ H = 2) {t : ℂ} (ht : t ∈ H)
    {ρ : ℂ ≃ₐ[ℚ] ℂ} (other : ρ t ≠ t) {σ : ℂ ≃ₐ[ℚ] ℂ} (fix : σ t = t) :
    H ≤ fixedBy σ := by
  let E := H ⊓ fixedBy σ
  have le : E ≤ H := inf_le_left
  have nz := Nat.pos_of_dvd_of_pos (finrank_dvd_of_le_right le) (finrank_pos (R := ℚ) (M := H))
  have ne : finrank ℚ E ≠ 1 := by
    intro one
    have h : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp one
    have bot : E ≤ fixedBy ρ := h ▸ bot_le
    exact other (bot (show t ∈ E from ⟨ht,fix⟩))
  have eq := IntermediateField.eq_of_le_of_finrank_le le (by omega)
  exact eq ▸ (show E ≤ fixedBy σ from inf_le_right)

theorem no_middle {m : ℕ} (prime : m.Prime) {H E K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (two : finrank ℚ H = 2) (size : finrank ℚ K = 2*m)
    (lo : H ≤ E) (hi : E ≤ K) (proper : ¬ K ≤ E) : E = H := by
  have lo' := finrank_dvd_of_le_right lo
  have hi' := finrank_dvd_of_le_right hi
  rw [two] at lo'
  rw [size] at hi'
  obtain ⟨r,hd⟩ := lo'
  rw [hd] at hi'
  have dvd : r ∣ m := (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp hi'
  rcases (Nat.dvd_prime prime).mp dvd with one|all
  · have pos : 0 < finrank ℚ E := by omega
    let := FiniteDimensional.of_finrank_pos pos
    exact (IntermediateField.eq_of_le_of_finrank_eq lo (by omega)).symm
  exact (proper (IntermediateField.eq_of_le_of_finrank_eq hi (by omega)).ge).elim

def dimField (U : Set I) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (fun i : ↥(univ.filter (· ∈ U)) => d i.val))

theorem field_space (cl : (B).IsClosedSupport U) :
    (dimField U).toSubalgebra.toSubmodule = space U := by
  apply adjoin_eq_span_of_products
  · have hu : fusionUnitClass ℂ ∈ U := cl.unit
      (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)
    exact Submodule.subset_span ⟨⟨_,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,simpleDimension_unit C⟩
  intro i j
  exact image_mem (W := U) (fun k occ => cl.mul (mem_filter.mp i.property).2
    (mem_filter.mp j.property).2 occ)

theorem field_degree (cl : (B).IsClosedSupport U) : finrank ℚ (dimField U) = degree U := by
  change finrank ℚ (dimField U).toSubalgebra.toSubmodule = _
  rw [field_space cl]
  rfl

theorem field_mem (cl : (B).IsClosedSupport U) {t : ℂ} :
    t ∈ dimField U ↔ t ∈ space U := by
  change t ∈ (dimField U).toSubalgebra.toSubmodule ↔ _
  rw [field_space cl]

theorem field_le (le : U ⊆ W) : dimField U ≤ dimField W := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_adjoin ℚ _ ⟨⟨i.val,mem_filter.mpr ⟨mem_univ _,le (mem_filter.mp i.property).2⟩⟩,rfl⟩

theorem units_closed (n : ℕ) (x : I) : (B).IsClosedSupport (unitActors n x) := by
  rw [show unitActors n x = {i | (unitStage n x).mem i} from Set.ext fun _ => unitStage_iff.symm]
  exact closed_labels _

end OrbitDegree
end CatLib.Frobenius.Tower
