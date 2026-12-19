/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:00:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitFlag

/-! # Combining suborbit cancellation with local rank and fusion shifts -/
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
variable {p : PivotalStructure C}
local notation "δ" p:arg i:arg => pivotalDimension ℂ p (SimpleClass.rep i)

variable {L : Finset J → Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}
variable {γ : Type*} [Fintype γ]

/-- Representatives may be chosen using any algebraic-integer ratios
common to the selected embeddings. -/
structure Grouping (p : PivotalStructure C) (ρ : J → A) (U : Set I)
    (n : ℕ) (x : I) (γ : Type*) where
  rep : γ → I
  inside : ∀ t, rep t ∈ piece C n x
  index : I → γ
  coeff : I → Zbar
  outside : ∀ i ∉ U, coeff i = 0
  ratio : ∀ i ∈ U, ∀ r, ρ r (δ p i) = (coeff i : ℂ) * ρ r (δ p (rep (index i)))

variable (P) in
def Grouping.compress {U : Set I} (g : Grouping p ρ U n x γ) (v : I → κ) : γ → κ :=
  ∑ i, (v i * π (g.coeff i)) • Pi.single (g.index i) 1

omit [Fintype J] [P.IsMaximal] [Fintype γ] in
theorem Grouping.entry {U : Set I} (g : Grouping p ρ U n x γ) (v : I → κ) (t : γ) :
    g.compress P v t = ∑ i ∈ univ.filter (fun i => t = g.index i), v i * π (g.coeff i) := by
  simp [compress,Finset.sum_apply,Pi.single_apply,mul_ite,sum_filter]

variable (g : Grouping p ρ (retained V l y n x) n x γ)

def Grouping.projection (L : Finset J → Submodule (κ) (I → κ))
    (g : Grouping p ρ (retained V l y n x) n x γ) :
    (γ → κ) →ₗ[κ] ((I → κ) ⧸ L univ) :=
  Fintype.linearCombination (κ) (fun t => (L univ).mkQ (Pi.single (g.rep t) 1))

omit [P.IsMaximal] in
theorem FusionFlag.project (h : FusionFlag p V l y n x ρ L) (v : I → κ) :
    g.projection L (g.compress P v) = (L univ).mkQ v := by
  have single (t : γ) : g.projection L (Pi.single t 1) =
      (L univ).mkQ (Pi.single (g.rep t) 1) := by
    simp [Grouping.projection,Fintype.linearCombination_apply_single]
  have e (i : I) : π (g.coeff i) • (L univ).mkQ (Pi.single (g.rep (g.index i)) 1) =
      (L univ).mkQ (Pi.single i 1) := by
    by_cases hit : i ∈ retained V l y n x
    · have rel := h.ratio univ i hit.1 _ (g.inside _) (g.coeff i) (fun r _ => g.ratio i hit r)
      rw [← Submodule.ker_mkQ (L univ),LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero] at rel
      exact rel.symm
    rw [← map_smul,g.outside i hit,map_zero]
    have z : (0 : κ) • (Pi.single (g.rep (g.index i)) 1 : I → κ) = 0 := by ext; simp
    rw [z,map_zero,eq_comm,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact h.missing i hit
  simp only [Grouping.compress,map_sum,map_smul,single,mul_smul,e]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem FusionFlag.compressed_rank (h : FusionFlag p V l y n x ρ L) :
    Fintype.card J + finrank (κ) (LinearMap.ker (g.projection L)) = Fintype.card γ := by
  have onto : Function.Surjective (g.projection L) := by
    intro q
    obtain ⟨v,rfl⟩ := (L univ).mkQ_surjective q
    exact ⟨_,h.project g v⟩
  have eq := (g.projection L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,h.rank,card_univ,Module.finrank_pi] at eq
  exact eq

theorem FusionFlag.compressed_zero (h : FusionFlag p V l y n x ρ L)
    (tight : Fintype.card γ ≤ Fintype.card J) {v : I → κ} (hv : v ∈ L univ) :
    g.compress P v = 0 := by
  have z : finrank (κ) (LinearMap.ker (g.projection L)) = 0 := by
    have e := h.compressed_rank g
    omega
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
  apply inj
  rw [h.project g,map_zero,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hv


theorem FusionFlag.compressed_product (h : FusionFlag p V l y n x ρ L)
    (tight : Fintype.card γ ≤ Fintype.card J)
    (w : List (I × J)) (actors : ∀ t ∈ w, t.1 ∈ T n)
    (covers : (w.map Prod.snd).toFinset = univ) (v : I → κ) :
    g.compress P (shiftProduct p ρ w v) = 0 :=
  h.compressed_zero g tight (by simpa only [covers] using h.product w actors v)

theorem FusionFlag.grouped_multiplicities (h : FusionFlag p V l y n x ρ L)
    (tight : Fintype.card γ ≤ Fintype.card J) (ha : a ∈ T n)
    {i : I} (out : i ∉ retained V l y n x) (t : γ) :
    ∑ j ∈ univ.filter (fun j => t = g.index j),
      (PrimeOrbit.product a i j : κ) * π (g.coeff j) = 0 := by
  simpa only [Grouping.entry,Pi.zero_apply] using
    congrFun (h.compressed_zero g tight (h.boundary ha out)) t

/-- A second nonzero contribution must lie in the very same group. -/
theorem FusionFlag.second_output (h : FusionFlag p V l y n x ρ L)
    (tight : Fintype.card γ ≤ Fintype.card J) (ha : a ∈ T n)
    {i j : I} (out : i ∉ retained V l y n x)
    (nz : (PrimeOrbit.product a i j : κ) * π (g.coeff j) ≠ 0) :
    ∃ k ∈ retained V l y n x, k ≠ j ∧ g.index k = g.index j ∧
      (PrimeOrbit.product a i k : κ) * π (g.coeff k) ≠ 0 := by
  by_contra! no
  have e := h.grouped_multiplicities g tight ha out (g.index j)
  have hj : j ∈ univ.filter (fun k => g.index j = g.index k) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [sum_eq_single_of_mem j hj] at e
  · exact nz e
  intro k hk ne
  by_cases hit : k ∈ retained V l y n x
  · exact no k hit ne (mem_filter.mp hk).2.symm
  rw [g.outside k hit,map_zero,mul_zero]

end CatLib.Frobenius.Tower.OrbitDegree
