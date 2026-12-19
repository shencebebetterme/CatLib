/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:49:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedRelations
public import CatLib.FusionCategory.Frobenius.LocalConjugates

/-! # The common quotient for a family of local dimension characters -/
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

attribute [local instance] Ideal.Quotient.field
variable {J : Type*} [Fintype J] {ρ : J → (ℂ ≃ₐ[ℚ] ℂ)} [P.IsMaximal]
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P

def orbitVectors (n : ℕ) (x : I) (ρ : J → A) (r : J) (j : I) : ℂ :=
  if j ∈ piece C n x then ρ r (d j) else 0

theorem Separated.independent (sep : Separated (C := C) n ρ) (x : I) :
    LinearIndependent ℂ (orbitVectors n x ρ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w rel t
  have z : (∑ j ∈ O n x, (∑ r, w r * ρ r (d j)) * ρ t (d j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have e : ∑ r, w r * ρ r (d j) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        orbitVectors,(mem_filter.mp hj).2,ite_true] using congrFun rel j
    rw [e,zero_mul]
  rw [sep.pick x w t] at z
  exact (mul_eq_zero.mp z).resolve_right ((map_ne_zero_iff _ (ρ t).injective).mpr (mass_ne n x))

variable (P) in
abbrev orbitReduction (n : ℕ) (x : I) (ρ : J → A) :=
  reductionMap P (orbitVectors n x ρ)

variable (P) in
def reducedLabel (n : ℕ) (x : I) (ρ : J → A) (i : I) :=
  orbitReduction P n x ρ (Pi.single i 1)

omit [Fintype J] in
theorem label_expansion (r : I → κ) :
    orbitReduction P n x ρ r = ∑ j, r j • reducedLabel P n x ρ j := by
  unfold reducedLabel
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

omit [Fintype J] in
theorem label_vanish {u : J → I → ℂ} {c : I → (Zbar)}
    (e : ∀ r, ∑ j, (c j : ℂ) * u r j = 0) :
    reductionMap P u (fun j => π (c j)) = 0 :=
  reduction_kernel.mpr ⟨fun _ => 0,fun _ => Vanishes.zero (Ideal.IsMaximal.isPrime inferInstance),
    fun r => by rw [e]; simp⟩

omit [Fintype J] in
theorem label_outside {i : I} (out : i ∉ piece C n x) :
    reducedLabel P n x ρ i = 0 := by
  let c : I → (Zbar) := Pi.single i (1 : Zbar)
  have val (j : I) : (c j : ℂ) = if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [c,h]
  have eq : (Pi.single i 1 : I → κ) = fun j => π (c j) := by
    ext j
    by_cases h : j = i <;> simp [c,h]
  unfold reducedLabel
  rw [eq]
  apply label_vanish
  intro r
  simp only [val,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]
  simp [orbitVectors,out]

omit [Fintype J] in
theorem label_ratio {i j : I} (hi : i ∈ piece C n x) (hj : j ∈ piece C n x)
    (t : Zbar) (ratio : ∀ r, ρ r (d i) = (t : ℂ)*ρ r (d j)) :
    reducedLabel P n x ρ i = π t • reducedLabel P n x ρ j := by
  let c : I → (Zbar) := Pi.single i (1 : Zbar) - Pi.single j t
  have val (a : I) : (c a : ℂ) = (if a = i then 1 else 0) - (if a = j then (t : ℂ) else 0) := by
    simp only [c,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> simp
  have eq : (Pi.single i 1 : I → κ) - π t • (Pi.single j 1 : I → κ) = fun a => π (c a) := by
    ext a
    simp only [c,Pi.sub_apply,Pi.smul_apply,Pi.single_apply]
    split_ifs <;> simp
  unfold reducedLabel
  rw [← sub_eq_zero,← map_smul,← map_sub,eq]
  apply label_vanish
  intro r
  simp only [val,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  simp [orbitVectors,hi,hj,ratio]

theorem label_relation (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {c : I → ℤ} (kill : KilledRow n x b c) :
    orbitReduction P n x ρ (fun i => (c i : κ)) = 0 := by
  obtain ⟨f,hf,eq⟩ := local_conjugates place sep same kill
  have e : (fun i => (c i : κ)) = fun i => π (c i : Zbar) := by ext; simp
  rw [e]
  apply reduction_kernel.mpr
  refine ⟨fun j => if j ∈ piece C n x then f j else 0,fun j => ?_,?_⟩
  · dsimp only
    split
    next h => exact hf _ h
    exact Vanishes.zero place.1.isPrime
  intro r
  simp only [orbitVectors,mul_ite,mul_zero,← sum_filter]
  refine Eq.trans ?_ (eq r)
  apply sum_congr rfl
  intro j hj
  simp [(mem_filter.mp hj).2]


omit [Fintype J] in
theorem label_span : Submodule.span (κ) (Set.range (reducedLabel P n x ρ)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨c,rfl⟩ := (reducedRelations P (orbitVectors n x ρ)).mkQ_surjective z
  rw [show (reducedRelations P (orbitVectors n x ρ)).mkQ c = _ from label_expansion c]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem orbit_reduction_bound (sep : Separated (C := C) n ρ) (x : I) :
    Fintype.card J + finrank (κ) (reducedRelations P (orbitVectors n x ρ)) ≤ Fintype.card I :=
  reduction_bound P (sep.independent x)

theorem label_missing (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {i : I} (out : i ∉ V) : reducedLabel P n x ρ i = 0 := by
  by_cases hi : i ∈ piece C n x
  · have z := label_relation place sep same (single_killed test hi out)
    have eq : (fun j => ((if j = i then 1 else 0 : ℤ) : κ)) = (Pi.single i 1 : I → κ) := by
      ext j
      simp [Pi.single_apply]
    rwa [eq] at z
  exact label_outside hi

end CatLib.Frobenius.Tower.OrbitDegree
