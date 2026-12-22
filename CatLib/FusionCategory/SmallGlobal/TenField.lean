/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:28:59 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.QuarticPlaces
public import CatLib.NumberTheory.CyclotomicIntegerCriterion

/-! # Excluding the quartic case in spherical dimension ten -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))


local notation "G" => ℂ ≃ₐ[ℚ] ℂ
local notation "I" => (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)

include hs

theorem places_orthogonal (γ δ : G) (ne : place P γ ≠ place P δ) :
    ∑ i, γ (d i) * δ (d i) = 0 := by
  have h := cross_character (γ.toRingHom.comp (pivotalCharacter P))
    (δ.toRingHom.comp (pivotalCharacter P))
  rw [ite_eq_right (by
    intro eq
    apply ne
    apply adjoin_algHom_ext ℚ
    rintro x ⟨l,rfl⟩
    change γ (d l) = δ (d l)
    simpa using DFunLike.congr_fun eq (GrothendieckRing.of l.rep))] at h
  simpa [sphericalDimension_galois_real P hs] using h

variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
  (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include dim nw

theorem places_positive :
    ∃ f : L → ℂ, (∀ i, f i ≠ 0) ∧ ∀ γ : G, ∑ i, γ (d i) * f i = 0 := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let f := Complex.ofRealHom.comp χ
  have fp : dualCodegree f = F := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,f,ModularDimension.character_rightDual χ pos,pow_two]
  refine ⟨fun i => conj (f (GrothendieckRing.of i.rep)),fun i => by simpa [f] using (pos i).ne',
    fun γ => ?_⟩
  have diff : γ.toRingHom.comp (pivotalCharacter P) ≠ f := by
    intro eq
    have v := dualCodegree_conjugate_pivotal P hs γ.toRingEquiv
    rw [dim,map_ofNat] at v
    have eq' : F = 10 := fp.symm.trans ((congrArg dualCodegree eq).symm.trans v)
    exact nw ⟨10,by norm_num;exact_mod_cast eq'⟩
  have h := cross_character (γ.toRingHom.comp (pivotalCharacter P)) f
  rw [ite_eq_right diff] at h
  simpa using h

/-- Without a braiding, the spherical character generates a quadratic
field in the non-weakly-integral case. -/
theorem ten_field : Module.finrank ℚ (field P) = 2 := by
  refine (ten_degree P hs dim nw).resolve_right fun four => ?_
  obtain ⟨a,m,le⟩ := ten_conductor P hs dim
  obtain ⟨τ,move,inv⟩ := ten_involution P hs four le
  let : NeZero (2^(a+1)*5^(m+1)) := ⟨by positivity⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (2^(a+1)*5^(m+1))
  rw [indicatorValueField_eq_adjoin_root hζ] at le
  let := isAbelianGalois_of_le_cyclotomic hζ le
  obtain ⟨σ,h₁,h₂,h₃,h₄,all⟩ := paired_places P four τ move (fun i => (inv i).1)
  let b (i : L) := (d i - τ (d i))/2
  have bm (i) : b i ∈ field P := by
    have ht : τ (d i) ∈ field P := (AlgEquiv.restrictNormal_commutes τ (field P) ⟨_,mem P i⟩) ▸
      (τ.restrictNormal (field P) ⟨_,mem P i⟩).property
    exact div_mem (sub_mem (mem P i) ht) (by norm_num)
  have neg (i) : τ (b i) = -b i := by
    simp only [b,map_div₀,map_ofNat,map_sub,(inv i).1]
    ring
  have orb (i) (γ : G) : γ (b i ^ 2) = b i ^ 2 ∨ γ (b i ^ 2) = σ (b i ^ 2) := by
    have eq (δ : G) (h : place P γ = place P δ) : γ (b i) = δ (b i) :=
      DFunLike.congr_fun h (⟨_,bm i⟩ : field P)
    rcases all γ with h|h|h|h <;> simp [map_pow,eq _ h,neg]
  have real (γ : G) (i) : ((γ (b i)).re : ℂ) = γ (b i) := by
    apply Complex.conj_eq_iff_re.mp
    have h : conj (γ (τ (d i))) = γ (τ (d i)) := sphericalDimension_galois_real P hs (τ.trans γ) _
    simp only [b,map_div₀,map_sub,map_ofNat,h,sphericalDimension_galois_real P hs]
  choose t val small using fun i =>
    anti_trace (inv i).2 τ σ (neg i) (orb i) (real I i) (real σ i)
  obtain ⟨i,hi⟩ := move
  have diff : place P τ ≠ place P I := fun h =>
    hi (DFunLike.congr_fun h (⟨_,mem P i⟩ : field P))
  have bb : ∑ j, b j ^ 2 = 5 := by
    have ort : ∑ j, d j * τ (d j) = 0 := places_orthogonal P hs I τ diff.symm
    have dim' : ∑ j, τ (d j)^2 = 10 := by simpa [map_ofNat] using congrArg τ dim
    simp_rw [b,div_pow,sub_sq,mul_assoc,← Finset.sum_div,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum,ort,dim,dim']
    norm_num
  have total : ∑ j, t j = 10 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_sum]
    simp_rw [val,Finset.sum_add_distrib,← map_pow σ,← map_sum σ]
    rw [bb,map_ofNat]
    norm_num
  obtain ⟨f,nz,zero⟩ := places_positive P hs dim nw
  refine short_support b (fun j => σ (b j)) f t small total (by intro j h; simp [h])
    nz ?_ ?_ ?_ bb i ?_
  · have z : ∑ j, d j * f j = 0 := zero I
    simp only [b,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib,z,zero]
    norm_num
  · have z : ∑ j, σ (τ (d j)) * f j = 0 := zero (τ.trans σ)
    simp only [b,map_div₀,map_ofNat,map_sub,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,
      Finset.sum_sub_distrib,z,zero]
    norm_num
  · have z₁ : ∑ j, d j * σ (d j) = 0 := places_orthogonal P hs I σ h₁.symm
    have z₂ : ∑ j, τ (d j) * σ (d j) = 0 := places_orthogonal P hs τ σ h₂.symm
    have z₃ : ∑ j, d j * σ (τ (d j)) = 0 := places_orthogonal P hs I (τ.trans σ) h₃.symm
    have z₄ : ∑ j, τ (d j) * σ (τ (d j)) = 0 := places_orthogonal P hs τ (τ.trans σ) h₄.symm
    simp only [b,map_div₀,map_ofNat,map_sub,div_mul_div_comm,sub_mul,mul_sub,← Finset.sum_div,
      Finset.sum_sub_distrib,z₁,z₂,z₃,z₄]
    norm_num
  · exact (map_ne_zero σ).mpr (div_ne_zero (sub_ne_zero.mpr hi.symm) (by norm_num))

end CatLib.SmallGlobal
