/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:24:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRelationTrace
public import CatLib.FusionCategory.Frobenius.UnitStage

/-! # Removing pivots of signed dimension relations modulo the obstruction prime -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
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

theorem Vanishes.of_dvd (pm : P.IsMaximal) (mem : (l : Zbar) ∈ P)
    {m : ℤ} (dv : (l : ℤ) ∣ m) : Vanishes P (m : ℂ) := by
  obtain ⟨r,rfl⟩ := dv
  exact ⟨1,fun t => pm.isPrime.ne_top (P.eq_top_of_isUnit_mem t isUnit_one),
    _,P.mul_mem_right (r : Zbar) mem,by simp⟩

/-- A relation is allowed to use the full orbit index as a multiplier. -/
def KilledRow (n : ℕ) (x : I) (b : ℂ) (c : I → ℤ) : Prop :=
  IsIntegral ℤ ((k x n : ℂ) * (∑ j ∈ O n x, (c j : ℂ) * d j) / b)

def Pivots (n : ℕ) (x : I) (b : ℂ) (l : ℕ) (R : Set I) : Prop :=
  ∀ i ∈ piece C n x, i ∉ R → ∃ c : I → ℤ, KilledRow n x b c ∧
    ∀ j ∈ piece C n x, j ∉ R → (l : ℤ) ∣ (if j = i then 1 else 0) - c j

theorem pivot_span (place : AtPlace s b l P) (le : H ≤ K n)
    (stay : ¬ MovesOver (K n) H P) {R : Set I} (piv : Pivots n x b l R)
    (L : Submodule ℚ ℂ) (stable : ∀ t ∈ H, ∀ z ∈ L, t*z ∈ L)
    (retain : ∀ j ∈ piece C n x, j ∈ R → d j ∈ L) :
    orbitSpan n x ≤ L := by
  apply relation_elimination place le stay L stable
  intro i hi
  by_cases keep : i ∈ R
  · exact Or.inl (retain i hi keep)
  obtain ⟨c,kill,dv⟩ := piv i hi keep
  let r := fun j => (if j = i then 1 else 0 : ℤ) - c j
  let z := ∑ j ∈ O n x, (c j : ℂ) * d j
  refine Or.inr ⟨(k x n : ℂ) * z,fun j => if j ∈ R then 0 else (r j : ℂ),
    (isIntegral_natCast _).mul (IsIntegral.sum _ fun j _ =>
      (isIntegral_intCast _).mul (dim_integral C j)),kill,?_,?_⟩
  · intro j hj
    constructor
    · rw [mul_assoc]
      refine (K n).mul_mem ((K n).natCast_mem _) ?_
      unfold z
      rw [sum_mul]
      refine (K n).sum_mem fun t ht => ?_
      rw [mul_assoc]
      refine (K n).mul_mem ((K n).intCast_mem _) (product_mem ?_)
      rwa [(piece_eq_iff ..).mpr (mem_filter.mp ht).2]
    by_cases h : j ∈ R
    · simp only [h,ite_true]
      exact ⟨H.zero_mem,Vanishes.zero place.1.isPrime⟩
    simp only [h,ite_false]
    exact ⟨H.intCast_mem _,Vanishes.of_dvd place.1 place.2.1 (dv j hj h)⟩
  have nz : (k x n : ℂ) ≠ 0 := left_ne_zero_of_mul
    ((index_weight s x n) ▸ categoricalDimOfIso_ne_zero ℂ s)
  have row : d i - z = ∑ j ∈ O n x, (r j : ℂ) * d j := by
    simp only [r,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,
      sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_filter,mem_univ,
      true_and,hi,ite_true,z]
  rw [mul_div_cancel_left₀ _ nz,← sub_sub,row,← sum_sub_distrib]
  apply L.sum_mem
  intro j hj
  by_cases h : j ∈ R
  · simp only [h,ite_true,zero_mul,sub_zero]
    simpa only [Rat.smul_def,Rat.cast_intCast] using
      L.smul_mem (r j : ℚ) (retain j (mem_filter.mp hj).2 h)
  simp only [h,ite_false,sub_self]
  exact L.zero_mem

theorem bottom_stable (L : Submodule ℚ ℂ) :
    ∀ t ∈ (⊥ : IntermediateField ℚ ℂ), ∀ w ∈ L, t*w ∈ L := by
  intro t ht w hw
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp ht
  simpa only [Algebra.smul_def] using L.smul_mem q hw

theorem pivot_card (place : AtPlace s b l P) (stay : ¬ MovesOver (K n) ⊥ P)
    {R : Set I} (piv : Pivots n x b l R) :
    finrank ℚ (orbitSpan n x) ≤ (univ.filter (· ∈ piece C n x ∩ R)).card := by
  have incl : orbitSpan n x ≤ space (piece C n x ∩ R) := by
    exact pivot_span place bot_le stay piv _ (bottom_stable _)
      fun j hj h => member (U := piece C n x ∩ R) ⟨hj,h⟩
  refine (Submodule.finrank_mono incl).trans ?_
  convert degree_le (piece C n x ∩ R) using 2
  congr 1
  ext
  simp

theorem KilledRow.restrict (test : ScalarTest s V l b) {c : I → ℤ}
    (kill : KilledRow n x b c) (m : ℤ) :
    KilledRow n x b (fun j => if j ∈ V then m*c j else 0) := by
  let t := (k x n : ℂ)
  have drop : IsIntegral ℤ (∑ j ∈ O n x,
      if j ∈ V then 0 else (m : ℂ) * t * (c j : ℂ) * (d j / b)) := by
    apply IsIntegral.sum
    intro j _
    split
    · exact isIntegral_zero
    next h => exact (((isIntegral_intCast m).mul (isIntegral_natCast _)).mul
      (isIntegral_intCast _)).mul ((test.support j).mp h)
  unfold KilledRow at *
  convert ((isIntegral_intCast m).mul kill).sub drop using 1
  simp only [mul_sum,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ V <;> simp only [hj,ite_true,ite_false,Int.cast_mul,Int.cast_zero,t] <;> ring

theorem single_killed (test : ScalarTest s V l b) (hi : y ∈ piece C n x)
    (out : y ∉ V) : KilledRow n x b (fun j => if j = y then 1 else 0) := by
  unfold KilledRow
  rw [sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  · simp only [ite_true,Int.cast_one,one_mul,mul_div_assoc]
    exact (isIntegral_natCast _).mul ((test.support y).mp out)
  intro j _ ne
  simp [ne]

/-- A nonzero surviving entry allows that label to be removed along
with every missing label. No sparsity of the row is required. -/
theorem remove_one (test : ScalarTest s V l b) (pr : l.Prime)
    {c : I → ℤ} (kill : KilledRow n x b c) (nz : ¬ (l : ℤ) ∣ c y) :
    Pivots n x b l (V \ {y}) := by
  intro i hi out
  by_cases hit : i ∈ V
  · have eq : i = y := by_contra fun ne => out ⟨hit,ne⟩
    subst i
    obtain ⟨u,v,e⟩ := (Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr nz
    refine ⟨_,kill.restrict test v,?_⟩
    intro j _ hj
    by_cases hv : j ∈ V
    · have eq : j = y := by_contra fun ne => hj ⟨hv,ne⟩
      subst j
      simp only [ite_true,hit]
      exact ⟨u,by linear_combination -e⟩
    have ne : j ≠ y := fun h => hv (h.symm ▸ hit)
    simp [hv,ne]
  exact ⟨_,single_killed test hi hit,fun j _ _ => by simp⟩

theorem tight_dvd (test : ScalarTest s V l b) (pr : l.Prime)
    (place : AtPlace s b l P) (stay : ¬ MovesOver (K n) ⊥ P)
    (tight : (univ.filter (· ∈ piece C n x ∩ V)).card ≤ finrank ℚ (orbitSpan n x))
    {c : I → ℤ} (kill : KilledRow n x b c) (hy : y ∈ piece C n x) (hit : y ∈ V) :
    (l : ℤ) ∣ c y := by
  by_contra nz
  have small : finrank ℚ (orbitSpan n x) ≤
      (univ.filter (· ∈ piece C n x ∩ (V \ {y}))).card := by
    convert pivot_card place stay (remove_one test pr kill nz) using 2
    congr 1
  apply (not_lt_of_ge (tight.trans small))
  apply card_lt_card
  refine ⟨fun j hj => ?_,fun sub => ?_⟩
  · obtain ⟨u,m,h,_⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨u,m,h⟩
  exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ y,hy,hit⟩))).2.2.2 rfl

end CatLib.Frobenius.Tower.OrbitDegree
