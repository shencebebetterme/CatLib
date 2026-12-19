/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:55:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeTest

/-! # The largest subfield of the stage preserving the surviving span -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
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

def multipliers (L : Submodule ℚ ℂ) [FiniteDimensional ℚ L] : IntermediateField ℚ ℂ where
  carrier := {t | ∀ z ∈ L, t * z ∈ L}
  add_mem' := by
    intro a b ha hb z hz
    rw [add_mul]
    exact L.add_mem (ha z hz) (hb z hz)
  mul_mem' := by
    intro a b ha hb z hz
    rw [mul_assoc]
    exact ha _ (hb z hz)
  zero_mem' := by intro z _; rw [zero_mul]; exact L.zero_mem
  one_mem' := by intro z h; rwa [one_mul]
  algebraMap_mem' := by
    intro q z hz
    simpa only [Algebra.smul_def] using L.smul_mem q hz
  inv_mem' := by
    intro t ht z hz
    by_cases ne : t = 0
    · rw [ne,inv_zero,zero_mul]; exact L.zero_mem
    let f : L →ₗ[ℚ] L :=
      { toFun := fun w => ⟨_,ht w w.property⟩
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _) }
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (mul_left_cancel₀ ne (congrArg Subtype.val eq))
    obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨z,hz⟩
    have e : t * w.val = z := congrArg Subtype.val hw
    rw [← e,inv_mul_cancel_left₀ ne]
    exact w.property

def stableField (n : ℕ) (x : I) (V : Set I) : IntermediateField ℚ ℂ :=
  K n ⊓ multipliers (space (piece C n x ∩ V))

theorem stable_iff {t : ℂ} (mem : t ∈ K n) :
    t ∈ stableField n x V ↔ ∀ i ∈ piece C n x ∩ V, t * d i ∈ space (piece C n x ∩ V) := by
  refine ⟨fun h _ hi => h.2 _ (member hi),fun act => ⟨mem,?_⟩⟩
  intro z hz
  have get (U : Set I) (i : ↥(univ.filter (· ∈ U))) : i.val ∈ U :=
    (mem_filter.mp i.property).2
  induction hz using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    exact act _ (get _ i)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem moves_stable (test : ScalarTest s V l b) {P : Ideal (integralClosure ℤ ℂ)}
    (place : AtPlace s b l P) (thin : space (piece C n x ∩ V) ≠ orbitSpan n x) :
    MovesOver (K n) (stableField n x V) P := by
  by_contra stay
  exact thin (relative_span test place (show stableField n x V ≤ K n from inf_le_left)
    (fun _ ht => ht.2) stay)

theorem crosses_of_moved (σ : A) (fix : stableField n x V ≤ fixedBy σ)
    (ha : a ∈ T n) (mv : σ (d a) ≠ d a) :
    ∃ i ∈ piece C n x ∩ V, d a * d i ∉ space (piece C n x ∩ V) ∧
      ∃ j ∈ piece C n x, j ∉ V ∧ (B).Occurs a i j := by
  have mem := (field_mem (closed_stage (B) n)).mpr (member ha)
  have no := mt (stable_iff (x := x) (V := V) mem).mpr (fun h => mv (fix h))
  push Not at no
  obtain ⟨i,hi,out⟩ := no
  refine ⟨i,hi,out,?_⟩
  by_contra! all
  apply out
  apply image_mem
  intro j occ
  have hj := trans (B) (closed_stage (B) n) hi.1 ⟨a,ha,occ⟩
  exact ⟨hj,by_contra fun miss => occ (all j hj miss)⟩

end CatLib.Frobenius.Tower.OrbitDegree
