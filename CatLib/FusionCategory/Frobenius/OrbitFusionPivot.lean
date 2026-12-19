/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:31:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitLine

/-! # Ordinary fusion multiplicities on a surviving suborbit -/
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
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

local notation "k" => orbitIndex (B)
variable {i : SimpleClass C}

def fusionRow (p : PivotalStructure C) (a i j : I) : ℤ :=
  if pivotalDimension ℂ p j.rep = d j then PrimeOrbit.product a i j
  else -PrimeOrbit.product a i j

theorem fusionRow_dvd (p : PivotalStructure C) (a i j : I) :
    (l : ℤ) ∣ fusionRow p a i j ↔ (l : ℤ) ∣ PrimeOrbit.product a i j := by
  unfold fusionRow
  split <;> simp

theorem product_killed (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (ha : a ∈ T n) (hi : i ∈ piece C n x)
    (out : i ∉ V) : KilledRow n x b (fusionRow p a i) := by
  let δ := fun j : I => pivotalDimension ℂ p j.rep
  have row : ∑ j ∈ O n x, (fusionRow p a i j : ℂ) * d j = δ a * δ i := by
    unfold δ
    rw [← pivotalDimension_tensor,pivotalDimension_sum_simples]
    change _ = ∑ j : I, (PrimeOrbit.product a i j : ℂ) * pivotalDimension ℂ p j.rep
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases mem : j ∈ piece C n x
    · simp only [mem,ite_true,fusionRow]
      split
      next h => rw [h]
      next h =>
        rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs j)).resolve_left h]
        simp
    have z : PrimeOrbit.product a i j = 0 := by
      unfold PrimeOrbit.product
      rw [Int.natCast_eq_zero]
      exact by_contra fun ne => mem (PrimeOrbit.piece_mul ha hi ne)
    simp [mem,z]
  have ki : IsIntegral ℤ (δ i / b) := by
    have e := (test.support i).mp out
    unfold δ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with t|t
    · rwa [t]
    rw [t,neg_div]
    exact e.neg
  unfold KilledRow
  rw [row,mul_div_assoc,mul_div_assoc]
  exact (isIntegral_natCast _).mul ((pivotalDimension_isIntegral ℂ p a.rep).mul ki)

/-- There is no restriction on the other outputs of this tensor product. -/
theorem tight_fusion (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (pr : l.Prime) (place : AtPlace s b l P)
    (stay : ¬ MovesOver (K n) ⊥ P)
    (tight : (univ.filter (· ∈ piece C n x ∩ V)).card ≤ finrank ℚ (orbitSpan n x))
    (ha : a ∈ T n) (hi : i ∈ piece C n x) (out : i ∉ V) (hit : y ∈ V) :
    (l : ℤ) ∣ PrimeOrbit.product a i y := by
  by_cases occ : (B).Occurs a i y
  · exact (fusionRow_dvd p a i y).mp (tight_dvd test pr place stay tight
      (product_killed p hs test ha hi out)
      (trans (B) (closed_stage (B) n) hi ⟨a,ha,occ⟩) hit)
  have z : (fusionMultiplicity ℂ a.rep i.rep y.rep : ℝ) = 0 :=
    not_not.mp (mt (Perron.occurs ..).mpr occ)
  simp [PrimeOrbit.product,Nat.cast_eq_zero.mp z]

theorem unitPart_single {c : I → ℤ} (hy : y ∈ piece C n x)
    (alone : ∀ j ∈ unitBlock n x y, j ≠ y → c j = 0) :
    unitPart n x y c = (c y : ℂ) := by
  unfold unitPart
  rw [sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_univ _,hy⟩)]
  · have self : y ∈ unitBlock n x y := self_mem (B) (fusionBasedRingData_isFusion ℂ).2
      (closed_labels _) y
    simp [self,div_self ((signed_weights C).nonzero y)]
  intro j _ ne
  split
  next h => simp [alone j h ne]
  rfl

theorem isolated_fusion (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (pr : l.Prime) (place : AtPlace s b l P)
    (stay : ¬ MovesOver (K n) (dimField (unitActors n x)) P)
    (ha : a ∈ T n) (hi : i ∈ piece C n x) (out : i ∉ V)
    (hy : y ∈ piece C n x) (hit : y ∈ V)
    (small : (univ.filter (· ∈ piece C n x ∩ V)).card <
      finrank ℚ (orbitSpan n x) + (univ.filter (· ∈ unitBlock n x y)).card)
    (alone : ∀ j ∈ unitBlock n x y, (B).Occurs a i j → j = y) :
    (l : ℤ) ∣ PrimeOrbit.product a i y := by
  have e := part_vanishes p hs test place stay hy hit (product_killed p hs test ha hi out) small
  have zero (j : I) (hj : j ∈ unitBlock n x y) (ne : j ≠ y) : fusionRow p a i j = 0 := by
    have z : fusionMultiplicity ℂ a.rep i.rep j.rep = 0 :=
      by_contra fun h => ne (alone j hj ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr h)))
    simp [fusionRow,PrimeOrbit.product,z]
  rw [unitPart_single hy zero] at e
  have dv := Vanishes.rational (q := (fusionRow p a i y : ℚ)) place.1 pr place.2.1
    (by simpa using e)
  exact (fusionRow_dvd p a i y).mp (by simpa using dv)


/-- Rows of the ordinary fusion matrices with a missing input, viewed
as integer vectors. All stage actors and all missing inputs are allowed. -/
def tensorRows (n : ℕ) (x : I) (V : Set I) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ {r | ∃ a ∈ T n, ∃ i ∈ piece C n x, i ∉ V ∧ r = PrimeOrbit.product a i}

def orient (p : PivotalStructure C) (c : I → ℤ) (j : I) : ℤ :=
  if pivotalDimension ℂ p j.rep = d j then c j else -c j

theorem tensor_killed (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) {c : I → ℤ} (mem : c ∈ tensorRows n x V) :
    KilledRow n x b (orient p c) := by
  unfold tensorRows at mem
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,i,hi,out,rfl⟩ := h
    exact product_killed p hs test ha hi out
  | zero => simp [KilledRow,orient,isIntegral_zero]
  | add u v _ _ e f =>
    have eq : orient p (u + v) = orient p u + orient p v := by
      ext j
      simp only [orient,Pi.add_apply]
      split <;> ring
    unfold KilledRow at *
    rw [eq]
    simpa only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,mul_add,add_div] using e.add f
  | smul m u _ e =>
    have eq : orient p (m • u) = m • orient p u := by
      ext j
      simp only [orient,Pi.smul_apply]
      split <;> simp
    unfold KilledRow at *
    rw [eq]
    convert (isIntegral_intCast m).mul e using 1
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_mul,mul_assoc,← mul_sum]
    ring

/-- Row reduction modulo l uses only ordinary fusion multiplicities. -/
def FusionPivots (n : ℕ) (x : I) (V R : Set I) (l : ℕ) : Prop :=
  ∀ i ∈ piece C n x, i ∉ R → ∃ c ∈ tensorRows n x V,
    ∀ j ∈ piece C n x, j ∉ R → (l : ℤ) ∣ (if j = i then 1 else 0) - c j

theorem FusionPivots.pivots (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) {W R : Set I}
    (sub : V ⊆ W) (rows : FusionPivots n x W R l) : Pivots n x b l R := by
  have incl : tensorRows n x W ≤ tensorRows n x V := by
    apply Submodule.span_mono
    rintro r ⟨a,ha,j,hj,out,e⟩
    exact ⟨a,ha,j,hj,fun h => out (sub h),e⟩
  intro i hi out
  obtain ⟨c,mem,dv⟩ := rows i hi out
  let r := if pivotalDimension ℂ p i.rep = d i then c else -c
  have mr : r ∈ tensorRows n x V := by
    unfold r
    split
    · exact incl mem
    exact (tensorRows n x V).neg_mem (incl mem)
  refine ⟨_,tensor_killed p hs test mr,fun j hj away => ?_⟩
  have h := dv j hj away
  by_cases eq : j = i
  · subst j
    by_cases t : pivotalDimension ℂ p i.rep = d i <;> simpa [orient,r,t] using h
  simp only [eq,ite_false,zero_sub,dvd_neg] at h
  simp only [eq,ite_false,zero_sub,dvd_neg,orient,r]
  split <;> split <;> simpa using h

end CatLib.Frobenius.Tower.OrbitDegree
