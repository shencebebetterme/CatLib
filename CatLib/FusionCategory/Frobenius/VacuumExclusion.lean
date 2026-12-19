/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:15:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumMotion

/-! # Numerical exclusions by Galois vacuum size -/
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

variable {P : Ideal (integralClosure ℤ ℂ)}

theorem unit_field_of_small (p : PivotalStructure C) (hs : p.IsSpherical)
    (small : ∀ σ : A, dimField (unitActors (n+1) x) ≤ fixedBy σ → ‖(F) / σ (F)‖ ≤ 31/10) :
    dimField (unitActors (n+1) x) = K (n+1) := by
  have sub := units_le (n+1) x
  refine le_antisymm sub ?_
  let : FiniteDimensional ℚ (K (n+1)) := finite_stage C _
  have inside : K (n+1) ≤ algebraicClosure ℚ ℂ := by
    intro z hz
    exact mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨z,hz⟩ : K (n+1))).map (K (n+1)).val)
  intro z hz
  by_contra out
  obtain ⟨σ,fix,mv⟩ := RankFour.exists_aut_fixing_field_moving (sub.trans inside) (inside hz) out
  have keep : dimField (unitActors (n+1) x) ≤ fixedBy σ.toRatAlgEquiv := fun _ h => fix _ h
  exact (gap_over_units (σ := σ.toRatAlgEquiv) (n := n) (x := x) p hs (fun le => mv (le hz)) keep).not_ge (small _ keep)

theorem ratios_of_small_vacua (p : PivotalStructure C) (hs : p.IsSpherical)
    (short : (O (n+1) x).card < 2 * finrank ℚ (orbitSpan (n+1) x))
    (small : ∀ σ : A, dimField (unitActors (n+1) x) ≤ fixedBy σ → ‖(F) / σ (F)‖ ≤ 31/10)
    (hy : y ∈ piece C (n+1) x) : IsIntegral ℤ (d y / d x) ∧ IsIntegral ℤ (d x / d y) := by
  let S := unitStage (n+1) x
  have deg (i : I) : degree (orbit (B) S.mem i) = finrank ℚ (K (n+1)) := by
    rw [orbit_eq p hs,show {a | S.mem a} = unitActors (n+1) x from Set.ext fun _ => unitStage_iff,
      ← field_degree (units_closed _ _),unit_field_of_small p hs small]
  have hit := field_transitive p hs S (unitStage_sub _ _) deg short hy
  exact (inside ((piece_eq_iff ..).mp rfl) hit).2

theorem of_small_vacua (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (short : (O (n+1) x).card < 2 * finrank ℚ (orbitSpan (n+1) x))
    (small : ∀ σ : A, dimField (unitActors (n+1) x) ≤ fixedBy σ → ‖(F) / σ (F)‖ ≤ 31/10) :
    IsIntegral ℤ (D s / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,e⟩ := global_eq C s (n+1) x
  rw [e,norm_eq C s,mul_div_assoc]
  apply (isIntegral_natCast k).mul
  rw [weight,mass,sum_div]
  apply IsIntegral.sum
  intro i hi
  rw [← div_pow]
  exact (ratios_of_small_vacua p hs short small (mem_filter.mp hi).2).1.pow 2

/-- The prime and the large vacuum must be witnessed by the same automorphism. -/
theorem large_at_place (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (thin : space (piece C (n+1) x ∩ V) ≠ orbitSpan (n+1) x) :
    ∃ σ : A, stableField (n+1) x V ≤ fixedBy σ ∧
      contraction P (K (n+1)) ≠ P.comap (conjugateEmbedding (K (n+1)) σ) ∧
      31/10 < ‖(F) / σ (F)‖ ∧ CentralMotion p σ := by
  obtain ⟨σ,fix,ne,motion⟩ := detects_split p hs test place (Set.Subset.refl _) thin
  refine ⟨σ,fix,ne,?_,motion⟩
  have keep : dimField (unitActors (n+1) x) ≤ stableField (n+1) x V :=
    le_inf (units_le _ _) (fun t ht => units_stable test _ _ t ht)
  obtain ⟨a,ha,_,mv,_⟩ := motion n
  exact gap_over_units p hs (fun le => mv (le ((field_mem (closed_stage (B) _)).mpr (member ha))))
    (keep.trans fix)

end CatLib.Frobenius.Tower.OrbitDegree
