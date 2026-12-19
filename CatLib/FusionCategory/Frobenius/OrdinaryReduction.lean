/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:55:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitReductionRank

/-! # Reduction in the ordinary fusion basis -/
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

def ordinaryVectors (p : PivotalStructure C) (n : ℕ) (x : I) (ρ : J → A)
    (r : J) (i : I) : ℂ := if i ∈ piece C n x then ρ r (δ p i) else 0

omit [Fintype J] in
theorem ordinary_signed (p : PivotalStructure C) (hs : p.IsSpherical) (r : J) (i : I) :
    ordinaryVectors p n x ρ r i = if δ p i = d i then orbitVectors n x ρ r i
      else -orbitVectors n x ρ r i := by
  by_cases e : δ p i = d i
  · simp [ordinaryVectors,orbitVectors,e]
  have ne := (sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i)).resolve_left e
  simp only [e,ite_false]
  by_cases m : i ∈ piece C n x <;> simp [ordinaryVectors,orbitVectors,ne,m]

theorem Separated.ordinary (sep : Separated (C := C) n ρ)
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : I) :
    LinearIndependent ℂ (ordinaryVectors p n x ρ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w rel
  apply Fintype.linearIndependent_iff.mp (sep.independent x) w
  ext i
  have g := congrFun rel i
  by_cases e : δ p i = d i <;>
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      ordinary_signed p hs,e,ite_true,ite_false,mul_neg,sum_neg_distrib,neg_eq_zero] using g

omit [Fintype J] in
theorem ordinary_integral (p : PivotalStructure C) (n : ℕ) (x : I) (ρ : J → A) (r : J) (i : I) :
    IsIntegral ℤ (ordinaryVectors p n x ρ r i) := by
  unfold ordinaryVectors
  split
  · exact (pivotalDimension_isIntegral ℂ p i.rep).map (ρ r).toRingEquiv.toRingHom.toIntAlgHom
  exact isIntegral_zero

omit [Fintype J] in
theorem ordinary_eigen (p : PivotalStructure C) (ha : a ∈ T n) (x : I) (ρ : J → A) (r : J) (i : I) :
    ∑ j, (PrimeOrbit.product a i j : ℂ) * ordinaryVectors p n x ρ r j =
      ρ r (δ p a) * ordinaryVectors p n x ρ r i := by
  have same (j : I) (nz : PrimeOrbit.product a i j ≠ 0) :
      j ∈ piece C n x ↔ i ∈ piece C n x := by
    have ij : j ∈ piece C n i :=
      ⟨a,ha,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr (Int.natCast_ne_zero.mp nz))⟩
    exact ⟨fun h => trans (B) (closed_stage (B) _) h (back (B) (closed_stage (B) _) ij),
      fun h => trans (B) (closed_stage (B) _) h ij⟩
  have e : ∑ j, (PrimeOrbit.product a i j : ℂ) * δ p j = δ p a * δ p i := by
    rw [← pivotalDimension_tensor,pivotalDimension_sum_simples]
    simp only [PrimeOrbit.product,Int.cast_natCast]
    rfl
  unfold ordinaryVectors
  by_cases hi : i ∈ piece C n x
  · rw [ite_eq_left hi,← map_mul,← e,map_sum]
    simp only [map_mul,map_intCast]
    apply sum_congr rfl
    intro j _
    by_cases nz : PrimeOrbit.product a i j = 0
    · simp [nz]
    simp [(same j nz).mpr hi]
  simp only [hi,ite_false,mul_zero]
  apply sum_eq_zero
  intro j _
  by_cases nz : PrimeOrbit.product a i j = 0
  · simp [nz]
  simp [mt (same j nz).mp hi]

theorem ordinary_relation (p : PivotalStructure C) (hs : p.IsSpherical)
    (place : AtPlace s b l P) (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {c : I → ℤ} (kill : KilledRow n x b (orient p c)) :
    (fun i => (c i : κ)) ∈ reducedRelations P (ordinaryVectors p n x ρ) := by
  have h := label_relation place sep same kill
  rw [orbitReduction,reductionMap,← LinearMap.mem_ker,Submodule.ker_mkQ] at h
  obtain ⟨z,⟨f,hf,eq⟩,hz⟩ := h
  let g := fun i => if δ p i = d i then f i else -f i
  let w := fun i => if δ p i = d i then z i else -z i
  refine ⟨w,⟨g,fun i => ?_,?_⟩,?_⟩
  · by_cases e : δ p i = d i
    · simpa [g,e] using hf i
    simpa [g,e] using (hf i).mul (show IsIntegral ℤ (-1:ℂ) from isIntegral_one.neg)
  · intro r
    refine Eq.trans (b := ∑ i, f i * orbitVectors n x ρ r i) ?_ ((eq r).trans ?_)
    · apply sum_congr rfl
      intro i _
      by_cases e : δ p i = d i <;> simp [g,ordinary_signed p hs,e]
    apply sum_congr rfl
    intro i _
    by_cases e : δ p i = d i <;> simp [w,ordinary_signed p hs,e]
  intro i
  by_cases e : δ p i = d i <;> simp [w,hz,orient,e]


local notation "k" => orbitIndex (B)

def clearsRow (p : PivotalStructure C) (y : I) (n : ℕ) (x : I) (c : I → ℤ) : Prop :=
  IsIntegral ℤ ((k x n : ℂ) * (∑ i ∈ O n x, (c i : ℂ) * δ p i) / d y)

theorem clears_killed (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (out : y ∉ V)
    {c : I → ℤ} (h : clearsRow p y n x c) : KilledRow n x b (orient p c) := by
  have e : ∑ i ∈ O n x, (orient p c i : ℂ)*d i =
      ∑ i ∈ O n x, (c i : ℂ)*δ p i := by
    refine sum_congr rfl fun i _ => ?_
    unfold orient
    split
    next hi => rw [hi]
    next hi =>
      rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i)).resolve_left hi]
      simp
  unfold KilledRow
  rw [e]
  unfold clearsRow at h
  simpa only [div_mul_div_cancel₀ ((signed_weights C).nonzero y)] using h.mul ((test.support y).mp out)

end CatLib.Frobenius.Tower.OrbitDegree
