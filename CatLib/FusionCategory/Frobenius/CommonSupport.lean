/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:57:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeSupport

/-! # One support for the finite ring and the signed tests

The kernel of reduction is an additive subgroup of the dimension field.
On its complement, all the signed tests can be imposed simultaneously,
at every stage and for every label killed by reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "J" => SimpleClass (Center C)
local notation "N" => fusionMultiplicity ℂ
local notation "F" => restrictionCoeff ℂ (Center.forget C)
variable {R : Type} [CommRing R] [Finite R]
open IntrinsicSphericalization BalancedCover
local notation "M" => BalancedCover.signedCoefficient C

structure ReductionKernel (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (V : Set I) (Q : Submodule ℤ ℂ) : Prop where
  support : ∀ i, i ∈ V ↔ d i ∉ Q
  mul : ∀ i, ∀ z ∈ Q, d i * z ∈ Q
  exclude : ∀ z ∈ Q, z ≠ 0 → ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s / z)
  separates : ∀ i ∉ V, V ⊆ bad C i

namespace ReductionKernel
variable {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {V : Set (SimpleClass C)} {Q : Submodule ℤ ℂ} (k : ReductionKernel s V Q)
include k

theorem killed {i : I} (hi : i ∉ V) : d i ∈ Q :=
  Classical.byContradiction fun e => hi ((k.support i).mpr e)

theorem miss {i : I} (hi : i ∉ V) :
    ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  rw [norm_eq C s,← div_pow]
  exact fun h => k.exclude _ (k.killed hi) ((signed_weights C).nonzero i)
    (IsIntegral.of_pow (by decide : 0 < 2) h)

theorem relation {r : I → ℤ} (hr : r ∈ relations C V) : evaluate C r ∈ Q := by
  unfold relations at hr
  induction hr using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,a,rfl⟩ | ⟨i,rfl⟩ | ⟨a,b,rfl⟩
    · rw [evaluate_single]; exact k.killed hi
    · rw [evaluate_product]; exact k.mul a _ (k.killed hi)
    · rw [map_sub,evaluate_single,evaluate_single,simpleDimension_dual,sub_self]
      exact Q.zero_mem
    · rw [map_sub,evaluate_product,evaluate_product,mul_comm,sub_self]
      exact Q.zero_mem
  | zero => rw [map_zero]; exact Q.zero_mem
  | add _ _ _ _ a b => rw [map_add]; exact Q.add_mem a b
  | smul m _ _ a => rw [map_smul]; exact Q.smul_mem m a

theorem crossed : ¬ Crosses C V := by
  rintro ⟨a,i,y,hi,hy,one,uniq⟩
  have all := k.mul a _ (k.killed hi)
  rw [simpleDimension_product,← add_sum_erase _ _ (mem_univ y)] at all
  have rest : ∑ j ∈ univ.erase y, (M a i j : ℂ) * d j ∈ Q := by
    refine Q.sum_mem fun j hj => ?_
    by_cases h : j ∈ V
    · rw [uniq j h (mem_erase.mp hj).1,Int.cast_zero,zero_mul]
      exact Q.zero_mem
    simpa only [zsmul_eq_mul] using Q.smul_mem (M a i j) (k.killed h)
  have e := (Q.add_mem_iff_left rest).mp all
  apply (k.support y).mp hy
  rcases one with h | h <;> simpa [h] using e

theorem subcategory (S : ClosedSimpleClasses ℂ C) : S.categoricalDim ∉ Q := by
  let := SimpleClass.fintype ℂ S.Category
  have nz : S.categoricalDim ≠ 0 := by
    rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero ℂ _
  exact fun h => k.exclude _ h nz (S.globalIndex_isIntegral s)

theorem orbit (n : ℕ) (x : I) : weight C n x ∉ Q := by
  obtain ⟨m,h⟩ := global_eq C s n x
  have nz : weight C n x ≠ 0 := fun e => categoricalDimOfIso_ne_zero ℂ s (by rw [h,e,mul_zero])
  exact fun t => k.exclude _ t nz (by rw [h,mul_div_cancel_right₀ _ nz]; exact isIntegral_natCast _)

theorem branch {x : I} (hx : x ∉ V) : ∃ a ∈ V, Branch C x a := by
  by_contra no
  let S := scalarActors C x
  let f (a : I) := (M a x x : ℂ) * d a
  have other : ∑ a ∈ univ.filter (fun a => ¬ S.mem a), f a ∈ Q := by
    refine Q.sum_mem fun a ha => ?_
    by_cases z : M a x x = 0
    · simp [f,z]
    have out : a ∉ V := by
      intro v
      have acts (i : I) (vi : i ∈ V) (nz : M i x x ≠ 0) : ActsByCopies C x i := by
        intro j occ
        by_contra ne
        exact no ⟨i,vi,nz,j,ne,occ⟩
      apply (mem_filter.mp ha).2
      exact ⟨acts a v z,acts _ ((k.support _).mpr (by rw [simpleDimension_dual]; exact (k.support a).mp v))
        (by rwa [signed_transpose])⟩
    simpa only [f,zsmul_eq_mul] using Q.smul_mem (M a x x) (k.killed out)
  have total : ∑ a, f a ∈ Q := by
    rw [show ∑ a, f a = d x ^ 2 from sum_diagonal C x,sq]
    exact k.mul x _ (k.killed hx)
  rw [← sum_filter_add_sum_filter_not univ S.mem f] at total
  apply k.subcategory S
  rw [show S = scalarActors C x from rfl,← scalar_mass]
  exact (Q.add_mem_iff_left other).mp total

theorem obstruction (n : ℕ) {x : I} (hx : x ∉ V) : ObstructionSet C n x V := by
  refine ⟨hx,?_,?_,k.crossed,?_,k.branch hx,?_,?_,?_⟩
  · by_contra hu
    apply k.exclude _ (k.killed hu)
    · exact (signed_weights C).nonzero _
    rw [simpleDimension_unit,div_one]
    exact intrinsicDimension_isIntegral s
  · intro i
    rw [k.support,k.support,simpleDimension_dual]
  · intro i hi h
    exact (k.support i).mp hi (by simpa only [evaluate_single] using k.relation h)
  · intro y
    by_contra! h
    apply k.orbit n y
    exact Q.sum_mem fun i hi => by rw [sq]; exact k.mul i _ (k.killed (h i (mem_filter.mp hi).2))
  · intro y h
    exact k.orbit n y (by simpa only [weight,evaluate_trace] using k.relation h)
  · intro S h
    exact k.subcategory S (by simpa only [evaluate_subcategory] using k.relation h)

theorem center [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) : CenterObstruction p hs V := by
  constructor
  · intro b h
    have e := k.relation h
    rw [evaluate_signedRow p hs] at e
    apply k.exclude _ e
    · let := fusionCategory_center ℂ C
      rw [← centerDimension_eq_pivotalDimension p (ribbonCenterOfSpherical ℂ p hs)
        (centerBraidingTwist_induced p)]
      exact ribbonDimension_ne_zero _ b
    rw [intrinsic_eq_spherical s p hs]
    exact sphericalClass_divisibility ℂ p hs b.rep
  intro i hi
  exact (center_obstruction_of_failure p hs s i (k.miss hi)).twists i
    (obstruction_of_failure s i 0 (k.miss hi)).outside

end ReductionKernel
end CatLib.Frobenius.Tower
