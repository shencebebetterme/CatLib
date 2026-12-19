/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:35:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitFusionPivot
public import CatLib.FusionCategory.Frobenius.RelativeTest

/-! # A rank bound at one prime, including split primes

Keep only conjugates that induce the chosen prime of the stage field.
Their dimension vectors remain independent after removing pivots.
-/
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
variable {J : Type*} [Fintype J] {ρ : J → (ℂ ≃ₐ[ℚ] ℂ)}

def Separated (n : ℕ) (ρ : J → A) : Prop :=
  ∀ r t, r ≠ t → ∃ a ∈ T n, ρ r (d a) ≠ ρ t (d a)

omit [Fintype J] in
theorem Separated.orth (sep : Separated (C := C) n ρ) (x : I) {r t : J} (ne : r ≠ t) :
    ∑ i ∈ O n x, ρ r (d i) * ρ t (d i) = 0 := by
  obtain ⟨a,ha,move⟩ := sep r t ne
  let σ := (ρ r).trans (ρ t).symm
  have h (z : ℂ) : ρ t (σ z) = ρ r z := (ρ t).apply_symm_apply _
  have mv : σ (d a) ≠ d a := fun eq => move ((h _).symm.trans (congrArg (ρ t) eq))
  simpa only [map_sum,map_mul,h,map_zero] using congrArg (ρ t) (orthogonal σ ha mv x)

theorem Separated.pick (sep : Separated (C := C) n ρ) (x : I) (c : J → ℂ) (t : J) :
    ∑ i ∈ O n x, (∑ r, c r * ρ r (d i)) * ρ t (d i) = c t * ρ t (weight C n x) := by
  simp only [sum_mul]
  rw [sum_comm,sum_eq_single t]
  · simp only [weight,mass,map_sum,map_mul,sq,mul_sum,mul_assoc]
  · intro r _ ne
    simp only [mul_assoc,← mul_sum,sep.orth x ne,mul_zero]
  · simp

/-- A killed integer row acts on each of the selected conjugates
by a common row with coefficients in the maximal ideal. -/
theorem local_conjugates (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {c : I → ℤ} (kill : KilledRow n x b c) :
    ∃ f : I → ℂ, (∀ i ∈ piece C n x, Vanishes P (f i)) ∧
      ∀ t, ∑ i ∈ O n x, f i * ρ t (d i) = ∑ i ∈ O n x, (c i : ℂ) * ρ t (d i) := by
  let z := ∑ i ∈ O n x, (c i : ℂ)*d i
  let q := fun r => ρ r (z / weight C n x)
  refine ⟨fun i => ∑ r, q r * ρ r (d i),?_,?_⟩
  · intro i hi
    apply vanishing_sum place.1.isPrime
    intro r
    have eq : q r * ρ r (d i) = ρ r ((k x n : ℂ)*z*d i / D s) := by
      have kn : (k x n : ℂ) ≠ 0 := left_ne_zero_of_mul
        ((index_weight s x n) ▸ categoricalDimOfIso_ne_zero ℂ s)
      unfold q
      rw [← map_mul,index_weight s x n,mul_assoc,mul_div_mul_left _ _ kn,div_mul_eq_mul_div]
    rw [eq]
    refine relation_pair place ((isIntegral_natCast _).mul
      (IsIntegral.sum _ fun j _ => (isIntegral_intCast _).mul (dim_integral C j))) kill ?_ _ (same r)
    rw [mul_assoc]
    refine (K n).mul_mem ((K n).natCast_mem _) ?_
    rw [sum_mul]
    refine (K n).sum_mem fun j hj => ?_
    rw [mul_assoc]
    refine (K n).mul_mem ((K n).intCast_mem _) (product_mem ?_)
    rwa [(piece_eq_iff ..).mpr (mem_filter.mp hj).2]
  intro t
  rw [sep.pick x q t]
  unfold q
  rw [← map_mul,div_mul_cancel₀ _ (mass_ne n x)]
  simp only [z,map_sum,map_mul,map_intCast]


theorem local_independent (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {R : Set I} (piv : Pivots n x b l R) :
    LinearIndependent ℂ (fun t : J => fun j : ↥(univ.filter (· ∈ piece C n x ∩ R)) =>
      ρ t (d j.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w rel t
  let v := fun j : I => ∑ r, w r * ρ r (d j)
  have zero (j : I) (hj : j ∈ piece C n x) (hit : j ∈ R) : v j = 0 := by
    let u : ↥(univ.filter (· ∈ piece C n x ∩ R)) := ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hit⟩⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun rel u
  have all : ∀ j ∈ O n x, v j ∈ (⊥ : Submodule ℚ ℂ) := by
    apply local_elimination (H := ⊤) place.1.isPrime _ (by
      intro t _ z hz
      rw [show z = 0 by simpa using hz,mul_zero]
      exact Submodule.zero_mem _)
    intro i hi
    by_cases keep : i ∈ R
    · refine ⟨fun _ => 0,fun _ _ => ⟨trivial,Vanishes.zero place.1.isPrime⟩,?_⟩
      simp [zero i (mem_filter.mp hi).2 keep]
    obtain ⟨c,kill,dv⟩ := piv i (mem_filter.mp hi).2 keep
    obtain ⟨f,hf,eq⟩ := local_conjugates place sep same kill
    have acted : ∑ j ∈ O n x, f j * v j = ∑ j ∈ O n x, (c j : ℂ) * v j := by
      unfold v
      simp only [mul_sum]
      rw [sum_comm,sum_comm (s := O n x) (t := univ)]
      apply sum_congr rfl
      intro r _
      simp_rw [mul_left_comm _ (w r)]
      rw [← mul_sum,← mul_sum,eq]
    let g := fun j => (if j = i then 1 else 0 : ℤ) - c j
    refine ⟨fun j => f j + if j ∈ R then 0 else (g j : ℂ),fun j hj => ⟨trivial,?_⟩,?_⟩
    · apply (hf j (mem_filter.mp hj).2).add place.1.isPrime
      split
      · exact Vanishes.zero place.1.isPrime
      next h => exact Vanishes.of_dvd place.1 place.2.1 (dv j (mem_filter.mp hj).2 h)
    have rest : (∑ j ∈ O n x, (if j ∈ R then 0 else (g j : ℂ)) * v j) =
        ∑ j ∈ O n x, (g j : ℂ)*v j := by
      apply sum_congr rfl
      intro j hj
      split
      next h => rw [zero j (mem_filter.mp hj).2 h,mul_zero,mul_zero]
      rfl
    simp only [add_mul,sum_add_distrib,acted,rest]
    simp only [g,Int.cast_sub,Int.cast_ite,
      Int.cast_one,Int.cast_zero,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq',hi,ite_true,add_sub_cancel,sub_self,Submodule.zero_mem]
  have z := sep.pick x w t
  have ev : ∑ j ∈ O n x, v j * ρ t (d j) = 0 := sum_eq_zero fun j hj =>
    by rw [show v j = 0 by simpa using all j hj,zero_mul]
  exact (mul_eq_zero.mp (z.symm.trans ev)).resolve_right
    ((map_ne_zero_iff _ (ρ t).injective).mpr (mass_ne n x))

theorem local_rank (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {R : Set I} (piv : Pivots n x b l R) :
    Fintype.card J ≤ (univ.filter (· ∈ piece C n x ∩ R)).card := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using (local_independent place sep same piv).fintype_card_le_finrank


/-- Each independent local conjugate fixing H costs a full H-line
in any H-stable retained space. -/
theorem local_relative_degree (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {R : Set I} (piv : Pivots n x b l R)
    (stable : StableOn n x R H) (fix : ∀ r, H ≤ fixedBy (ρ r)) :
    finrank ℚ H * Fintype.card J ≤ degree (piece C n x ∩ R) := by
  let L : Submodule H ℂ :=
    { toAddSubmonoid := (space (piece C n x ∩ R)).toAddSubmonoid
      smul_mem' := fun t _ hw => stable _ t.property _ hw }
  let : FiniteDimensional ℚ L := finiteSpace _
  let : FiniteDimensional H L := FiniteDimensional.right ℚ H L
  let e := Module.finBasis H L
  let g (r : J) : L →ₗ[H] ℂ :=
    { toFun := fun u => ρ r u.val
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun t u => by
        change ρ r (t.val*u.val) = t.val * ρ r u.val
        rw [map_mul,show ρ r t.val = t.val from fix r t.property] }
  have ind : LinearIndependent ℂ (fun r : J => fun j => g r (e j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w rel t
    let f : L →ₗ[H] ℂ := ∑ r, w r • g r
    have zero : f = 0 := by
      apply e.ext
      intro j
      simpa only [f,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,LinearMap.zero_apply] using congrFun rel j
    refine Fintype.linearIndependent_iff.mp (local_independent place sep same piv) w ?_ t
    ext j
    let u : L := ⟨d j.val,member (U := piece C n x ∩ R) (mem_filter.mp j.property).2⟩
    have z : f u = 0 := by rw [zero,LinearMap.zero_apply]
    simpa only [f,LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using! z
  have bound : Fintype.card J ≤ finrank H L := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using ind.fintype_card_le_finrank
  exact (Nat.mul_le_mul_left (finrank ℚ H) bound).trans_eq (finrank_mul_finrank ℚ H L)

/-- Repeated or rationally dependent retained dimensions do not count
toward the number of distinct conjugates inducing the selected prime. -/
theorem local_degree (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {R : Set I} (piv : Pivots n x b l R) :
    Fintype.card J ≤ degree (piece C n x ∩ R) := by
  simpa only [IntermediateField.finrank_bot,one_mul] using
    local_relative_degree (H := ⊥) place sep same piv (bottom_stable _) (fun _ => bot_le)

/-- The same prime can be used for every orbit and every subfamily. -/
def LocalRanks (V : Set I) (l : ℕ) (P : Ideal (Zbar)) : Prop :=
  ∀ (n m : ℕ) (ρ : Fin m → A), Separated (C := C) n ρ →
    (∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r))) →
    ∀ x : I, m ≤ degree (piece C n x ∩ V) ∧
      (∀ W R, V ⊆ W → FusionPivots n x W R l →
        ∀ H : IntermediateField ℚ ℂ, StableOn n x R H → (∀ r, H ≤ fixedBy (ρ r)) →
          finrank ℚ H * m ≤ degree (piece C n x ∩ R)) ∧
      ∀ a ∈ T n, ∀ i ∈ piece C n x, i ∉ V → ∀ y,
        ¬ (l : ℤ) ∣ PrimeOrbit.product a i y → m ≤ degree (piece C n x ∩ (V \ {y}))

theorem local_ranks (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (pr : l.Prime) (place : AtPlace s b l P) :
    LocalRanks V l P := by
  intro n m ρ sep same x
  have bound (R : Set I) (piv : Pivots n x b l R) : m ≤ degree (piece C n x ∩ R) := by
    simpa only [Fintype.card_fin] using local_degree place sep same piv
  refine ⟨bound _ (fun _ hi out => ⟨_,single_killed test hi out,fun j _ _ => by simp⟩),
    fun _ _ sub rows _ stable fix => ?_,?_⟩
  · simpa only [Fintype.card_fin] using local_relative_degree place sep same
      (rows.pivots p hs test sub) stable fix
  intro a ha i hi out y nz
  exact bound _ (remove_one test pr (product_killed p hs test ha hi out)
    (mt (fusionRow_dvd p a i y).mp nz))


theorem LocalRanks.mono {W : Set I} (h : LocalRanks V l P) (sub : V ⊆ W) :
    LocalRanks W l P := by
  intro n m ρ sep same x
  obtain ⟨total,piv,mix⟩ := h n m ρ sep same x
  refine ⟨total.trans (Submodule.finrank_mono (space_subset
    (Set.inter_subset_inter_right _ sub))),fun _ _ t => piv _ _ (sub.trans t),?_⟩
  intro a ha i hi out y nz
  refine (mix a ha i hi (fun t => out (sub t)) y nz).trans ?_
  apply Submodule.finrank_mono
  apply space_subset
  exact fun _ hj => ⟨hj.1,sub hj.2.1,hj.2.2⟩

/-- A criterion for Theorem 1.1 which does not require uniqueness of
the prime over l. The retained span can be tested on any orbit. -/
theorem of_local_ranks (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (exclude : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n x) →
      ∀ P : Ideal (Zbar), P.IsMaximal → (l : Zbar) ∈ P → ¬ LocalRanks (bad C x) l P) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,_,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test pr
  exact exclude l pr (block_square test pr sub) P place.1 place.2.1
    ((local_ranks p hs test pr place).mono sub)


end CatLib.Frobenius.Tower.OrbitDegree
