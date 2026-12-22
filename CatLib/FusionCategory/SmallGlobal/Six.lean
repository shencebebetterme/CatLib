/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:54:25 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Places
public import CatLib.FusionCategory.SmallGlobal.Discriminant
public import CatLib.FusionCategory.Codegree.SafePrime

/-! # Spherical fusion categories in global dimensions six and seven -/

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

include hs

/-- The squared separation of the two rows sums to twice the global
dimension. The difference cannot be supported on a single simple because
both rows are orthogonal to the strictly positive character. -/
theorem quadratic_sum {n : ℕ} (dim : (∑ i, d i ^ 2) = (n:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (two : Module.finrank ℚ (field P) = 2) :
    ∃ m : L → ℤ, ∑ i, m i = 2*n ∧ (∀ i, m i = 0 ∨ m i = 5 ∨ 8 ≤ m i) ∧
      ∀ i, m i ≠ 0 → ∃ j, j ≠ i ∧ m j ≠ 0 := by
  obtain ⟨σ,ne,orb⟩ := quadratic P two
  choose m hm small using fun i => discriminant (pivotalDimension_isIntegral ℂ P i.rep) σ
    (fun τ => (orb τ).imp (fun h => h i) (fun h => h i))
    (Complex.conj_eq_iff_re.mp (sphericalDimension_real P hs _))
    (Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real P hs σ _))
  let φ := pivotalCharacter P
  let ψ := σ.toRingHom.comp φ
  refine ⟨m,?_,small,?_⟩
  · have zero := cross_character ψ φ
    rw [ite_eq_right ne] at zero
    have z : ∑ i, σ (d i) * d i = 0 := by
      simpa [φ,ψ,sphericalDimension_real P hs] using zero
    have dim' : ∑ i, σ (d i)^2 = (n:ℂ) := by simpa using congrArg σ dim
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_sum]
    simp_rw [hm,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [show ∀ i, 2 * d i * σ (d i) = 2 * (σ (d i) * d i) from fun i => by ring]
    rw [← Finset.mul_sum,z,dim,dim']
    push_cast
    ring
  · intro i nz
    by_contra! single
    have eq (j) (h : j ≠ i) : d j = σ (d j) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hm,single _ h,Int.cast_zero]))
    obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
    let f := Complex.ofRealHom.comp χ
    have fp : dualCodegree f = F := by
      rw [ModularDimension.globalFPDim_of_character χ pos]
      simp [dualCodegree,f,ModularDimension.character_rightDual χ pos,pow_two]
    have sep (g : GrothendieckRing C →+* ℂ) (h : dualCodegree g = n) : g ≠ f := by
      rintro rfl
      have e := fp.symm.trans h
      exact nw ⟨n,by push_cast; exact_mod_cast e⟩
    have sp : dualCodegree φ = n :=
      (dualCodegree_conjugate_pivotal P hs (RingEquiv.refl ℂ)).trans dim
    have sq : dualCodegree ψ = n := by
      have e := dualCodegree_conjugate_pivotal P hs σ.toRingEquiv
      rw [dim,map_natCast] at e
      exact e
    have h := congrArg₂ (· - ·) (cross_character φ f) (cross_character ψ f)
    rw [ite_eq_right (sep _ sp),ite_eq_right (sep _ sq),sub_self,← Finset.sum_sub_distrib] at h
    simp_rw [← sub_mul] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by
      have he : pivotalDimension ℂ P j.rep = σ (pivotalDimension ℂ P j.rep) := eq j hj
      simp [φ,ψ,← he])] at h
    have posi : f (GrothendieckRing.of i.rep) ≠ 0 := by
      simpa [f] using (pos i).ne'
    have hi := (mul_eq_zero.mp h).resolve_right (by simpa using posi)
    apply nz
    apply Int.cast_injective (α := ℂ)
    simpa [hm,φ,ψ] using hi

/-- Yu, Theorem 4.14. No braiding is needed. -/
theorem six (dim : (∑ i, d i ^ 2) = (6:ℂ)) :
    IsWeaklyIntegralFusion (C := C) ℂ := by
  by_contra nw
  have val : (∑ i, d i ^ 2) = ((6:ℕ):ℂ) := by simpa
  obtain ⟨low,div,high⟩ := bounds P hs (by decide : 0 < 6) val nw
  have pos := Module.finrank_pos (R := ℚ) (M := field P)
  have two : degree F = 2 := by have := Nat.le_of_dvd pos div; omega
  rw [two] at div
  obtain ⟨m,sm,small,other⟩ := quadratic_sum P hs val nw (by omega)
  norm_num at sm
  have nn (i) : 0 ≤ m i := by have := small i; omega
  have dv : (5:ℤ) ∣ ∑ i, m i := by
    apply Finset.dvd_sum
    intro i _
    rcases small i with e|e|e
    · simp [e]
    · simp [e]
    obtain ⟨j,hj,nz⟩ := other i (by omega)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j,i} : Finset L)) (f := m) (fun k _ _ => nn k)
    rw [Finset.sum_pair hj,sm] at pair
    have := small j
    omega
  omega

/-- Yu, Theorem 4.2, with the braiding hypothesis removed. -/
theorem seven (dim : (∑ i, d i ^ 2) = (7:ℂ)) : IsPointedTensorCategory (C := C) :=
  safe_prime_dimension P hs (by decide : Nat.Prime 7) (by simpa) (by decide) (by decide)

end CatLib.SmallGlobal
