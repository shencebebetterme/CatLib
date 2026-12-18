/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:30:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitSpan
public import CatLib.FusionCategory.Frobenius.SelectRows
public import CatLib.FusionCategory.Frobenius.SeparatedColumns

/-! # Fusion columns detect the whole rational dimension span

A full span on an orbit produces a nonzero minor after deleting
any target column. The acting stage may have larger rank.
-/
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
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C

def actionTable (n : ℕ) (x : I) :
    Matrix ↥(univ.filter (· ∈ T n)) ↥(univ.filter (· ∈ piece C n x)) ℚ :=
  Matrix.of fun a j => product a.val x j.val

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)

include hs in
theorem span_le_action (n : ℕ) (x : I) : finrank ℚ (orbitSpan n x) ≤ (actionTable n x).rank := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have eq : T n = S.mem := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  obtain ⟨c,nc,prop⟩ := projector_factor p hs S x
  let U := univ.filter (· ∈ T n)
  let J := univ.filter (· ∈ piece C n x)
  let A := actionTable n x
  let L : (U → ℚ) →ₗ[ℚ] ℂ :=
    { toFun := fun r => (∑ a, (r a : ℂ) * δ a.val) / c
      map_add' := by intros; simp [add_mul,sum_add_distrib,add_div]
      map_smul' := by intros; simp [Rat.smul_def,mul_assoc]; rw [← mul_sum,mul_div_assoc] }
  have image (j : J) : L (A.col j) = δ j.val := by
    have mem : j.val ∈ orbit (B) S.mem x := by rw [← eq]; exact (mem_filter.mp j.property).2
    change (∑ a : U, ((product a.val x j.val : ℚ) : ℂ) * δ a.val) / c = _
    rw [div_eq_iff nc,mul_comm,← prop _ mem,OrbitProjector.entry,← eq]
    simp only [product,Int.cast_natCast]
    exact (sum_subtype U (by simp : ∀ i, i ∈ U ↔ i ∈ U)
      (fun i => (N i.rep x.rep j.val.rep : ℂ) * δ i)).symm
  let W := Submodule.span ℚ (Set.range A.col)
  have incl : orbitSpan n x ≤ W.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have mem : δ j.val ∈ W.map L :=
      ⟨A.col j,Submodule.subset_span ⟨j,rfl⟩,image j⟩
    change d j.val ∈ W.map L
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs j.val) with e|e
    · exact e ▸ (show pivotalDimension ℂ p j.val.rep ∈ W.map L from mem)
    exact (W.map L).neg_mem_iff.mp
      (e ▸ (show pivotalDimension ℂ p j.val.rep ∈ W.map L from mem))
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le L W)

include hs in
theorem full_columns (n : ℕ) (x : I)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x)) :
    LinearIndependent ℚ (actionTable n x).col := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card ↥(univ.filter (· ∈ piece C n x)) =
    finrank ℚ (Submodule.span ℚ (Set.range (actionTable n x).col))
  rw [← Matrix.rank_eq_finrank_span_cols]
  exact le_antisymm (by rw [Fintype.card_coe]; exact full.trans (span_le_action p hs _ _))
    (actionTable n x).rank_le_card_width

def stageDet (x : I) {k : ℕ} (e a : Fin k → I) : ℤ :=
  (Matrix.of (fun i j => product (a i) x (e j))).det

include hs in
theorem select_stage (n : ℕ) (x : I)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    {k : ℕ} (e : Fin k → I) (inj : Function.Injective e) (mem : ∀ j, e j ∈ piece C n x) :
    ∃ a : Fin k → I, (∀ i, a i ∈ T n) ∧ stageDet x e a ≠ 0 := by
  let U := univ.filter (· ∈ T n)
  let J := univ.filter (· ∈ piece C n x)
  let j (r : Fin k) : J := ⟨e r,mem_filter.mpr ⟨mem_univ _,mem r⟩⟩
  have lift : Function.Injective j := fun i l eq => inj (congrArg Subtype.val eq)
  let M (a : U) (i : Fin k) := product a.val x (e i)
  obtain ⟨a,ne⟩ := select_rows M ((full_columns p hs n x full).comp j lift)
  exact ⟨fun i => (a i).val,fun i => (mem_filter.mp (a i).property).2,ne⟩

include hs in
theorem full_span_minor (n : ℕ) (x : I)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ finrank ℚ (orbitSpan (n+1) x)) :
    ∃ m : ℤ, m ≠ 0 ∧ Minor x m := by
  let J := univ.filter (· ∈ piece C (n+1) x)
  let K := J.erase x
  let k := Fintype.card K
  let e : Fin k ≃ K := (Fintype.equivFin K).symm
  let col (i : Fin k) := (e i).val
  have inj : Function.Injective col := fun i l eq => e.injective (Subtype.ext eq)
  have mem (i : Fin k) := (mem_filter.mp (mem_erase.mp (e i).property).2).2
  obtain ⟨a,ha,ne⟩ := select_stage p hs _ _ full col inj mem
  have cover (u : I) (hu : u ∈ piece C (n+1) x) (diff : u ≠ x) : u ∈ Set.range col := by
    let v : K := ⟨u,mem_erase.mpr ⟨diff,mem_filter.mpr ⟨mem_univ _,hu⟩⟩⟩
    exact ⟨e.symm v,congrArg Subtype.val (e.apply_symm_apply v)⟩
  exact ⟨_,ne,n,x,k,col,a,cover,fun i u occ => cover u ⟨_,ha i,occ⟩,dvd_mul_right _ _⟩

end PrimeOrbit
end CatLib.Frobenius.Tower
