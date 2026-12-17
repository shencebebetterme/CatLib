/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:29:14 +08:00
-/
module

public import CatLib.Modular.CongruenceGaloisWord
public import CatLib.Modular.CongruenceCoordinates
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Algebra.BigOperators.Associated

/-! # Descent of the modular action to a finite congruence quotient -/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped Classical MatrixGroups BigOperators

/-- Reduction of integral unimodular matrices at level `N`. -/
abbrev reduction (N : ℕ) : SL(2,ℤ) →* SL(2,ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- Shearing the top row of a unimodular matrix over `ℤ/Nℤ` gives a unit
pivot. At each prime divisor of `N` one can retain the top entry if it is
nonzero, and use the bottom entry otherwise. -/
private theorem exists_unit_pivot {N : ℕ} [NeZero N] (M : SL(2,ZMod N)) :
    ∃ k : ZMod N, IsUnit (M 0 0+k*M 1 0) := by
  let a := (M 0 0).val
  let c := (M 1 0).val
  let P := N.primeFactors.filter (fun p => ¬p∣a)
  let k := ∏ p ∈ P, p
  have cop : (a+k*c).Coprime N := by
    by_contra h
    obtain ⟨p,hp,hdiv,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases ha : p∣a
    · have hk : ¬p∣k := by
        intro d
        obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp d
        have hq' := Finset.mem_filter.mp hq
        exact hq'.2 ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq'.1)).mp hpq ▸ ha)
      have hc : p∣c := (hp.dvd_mul.mp ((Nat.dvd_add_right ha).mp hdiv)).resolve_left hk
      let : Fact p.Prime := ⟨hp⟩
      let f := ZMod.castHom hN (ZMod p)
      have za : f (M 0 0)=0 := by
        rw [← ZMod.natCast_zmod_val (M 0 0),map_natCast]
        exact (ZMod.natCast_eq_zero_iff ..).mpr ha
      have zc : f (M 1 0)=0 := by
        rw [← ZMod.natCast_zmod_val (M 1 0),map_natCast]
        exact (ZMod.natCast_eq_zero_iff ..).mpr hc
      have det := congrArg f M.property
      rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,za,zc,zero_mul,mul_zero,sub_zero,map_one] at det
      exact zero_ne_one det
    · have hk : p∣k := Finset.dvd_prod_of_mem (fun p : ℕ => p)
          (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hN,NeZero.ne N⟩,ha⟩)
      exact ha ((Nat.dvd_add_left (dvd_mul_of_dvd_left hk c)).mp hdiv)
  exact ⟨k,by simpa [a,c] using (ZMod.isUnit_iff_coprime (a+k*c) N).mpr cop⟩

/-- A unimodular pair of residues can be sheared to a unit modulo any
positive integer. The same shear works for every choice of integer lifts. -/
theorem exists_unit_shear {N : ℕ} [NeZero N] {u v : ZMod N} (cop : IsCoprime u v) :
    ∃ k : ℕ, IsUnit (u + k*v) := by
  obtain ⟨a,b,h⟩ := cop
  let M : SL(2,ZMod N) := ⟨!![u,-b;v,a], by
    rw [Matrix.det_fin_two]
    change u*a-(-b)*v=1
    linear_combination h⟩
  obtain ⟨k,hk⟩ := exists_unit_pivot M
  change IsUnit (u+k*v) at hk
  exact ⟨k.val,by simpa only [ZMod.natCast_zmod_val] using hk⟩

private theorem lu {A : Type*} [CommRing A] (M : SL(2,A)) (u : Aˣ) (pivot : (u:A)=M 0 0) :
    lower (M 1 0*(↑u⁻¹:A)) * diagonal u * upper ((↑u⁻¹:A)*M 0 1)=M := by
  apply Subtype.ext
  change !![1,0;_,1] * !![_,0;0,_] * !![1,_;0,1] = M.val
  have det := M.property
  rw [Matrix.det_fin_two,←pivot] at det
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_assoc]
  · exact pivot
  · linear_combination -(↑u⁻¹:A)*det + (M 1 1)*u.inv_mul

/-- Every determinant-one matrix modulo a positive level lifts to an
integral determinant-one matrix. -/
theorem reduction_surjective (N : ℕ) [NeZero N] : Function.Surjective (reduction N) := by
  let G := (reduction N).range
  have up (x : ZMod N) : upper x∈G := by
    refine ⟨upper (x.val:ℤ),?_⟩
    apply Subtype.ext
    ext i j
    rw [SL_reduction_mod_hom_val]
    fin_cases i <;> fin_cases j <;> simp [upper]
  have low (x : ZMod N) : lower x∈G := by
    refine ⟨lower (x.val:ℤ),?_⟩
    apply Subtype.ext
    ext i j
    rw [SL_reduction_mod_hom_val]
    fin_cases i <;> fin_cases j <;> simp [lower]
  have inv : inversion (ZMod N)∈G := by
    refine ⟨inversion ℤ,?_⟩
    apply Subtype.ext
    ext i j
    rw [SL_reduction_mod_hom_val]
    fin_cases i <;> fin_cases j <;> simp [inversion]
  have dg (u : (ZMod N)ˣ) : diagonal u∈G := by
    apply (G.mul_mem_cancel_right inv).mp
    rw [←diagonal_word]
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (up _) inv) (up _)) inv) (up _)
  intro M
  obtain ⟨k,hk⟩ := exists_unit_pivot M
  let B := upper k * M
  have pivot : B 0 0=M 0 0+k*M 1 0 := by change (!![1,k;0,1] * M.val) 0 0= _; simp [Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨u,hu⟩ := pivot ▸ hk
  have mem : B∈G := (lu B u hu) ▸ G.mul_mem (G.mul_mem (low _) (dg u)) (up _)
  exact (G.mul_mem_cancel_left (up k)).mp mem

/-- A modular representation trivial on the principal congruence subgroup
descends, with the same values on all integral lifts. -/
theorem exists_congruence_descent {N : ℕ} [NeZero N] {H : Type*} [Group H]
    (ρ : SL(2,ℤ) →* H) (kernel : CongruenceSubgroup.Gamma N ≤ ρ.ker) :
    ∃ ρN : SL(2,ZMod N) →* H, ∀ g, ρN (reduction N g)=ρ g := by
  let K := (reduction N).ker
  let e := QuotientGroup.liftEquiv K (reduction_surjective N) rfl
  let f := QuotientGroup.lift K ρ kernel
  refine ⟨f.comp e.symm.toMonoidHom,fun g => ?_⟩
  change f (e.symm (e (g : _ ⧸ K)))=ρ g
  rw [e.symm_apply_apply]
  rfl

@[simp] theorem reduction_inversion (N : ℕ) : reduction N ModularGroup.S=inversion (ZMod N) := by
  apply Subtype.ext
  ext i j
  rw [SL_reduction_mod_hom_val]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S,inversion]

@[simp] theorem reduction_translation (N : ℕ) : reduction N ModularGroup.T=upper 1 := by
  apply Subtype.ext
  ext i j
  rw [SL_reduction_mod_hom_val]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.T,upper]

/-- The descended action has the integral action's simple-basis coordinates. -/
def CongruenceMatrices.ofKernel {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
    {θ : L → ℂ} {S : L → L → ℂ}
    (ρ : SL(2,ℤ) →* (EuclideanSpace ℂ L ≃ₗᵢ[ℂ] EuclideanSpace ℂ L))
    (inversion_entry : ∀ i j : L, ρ ModularGroup.S (basisVector i) j=S i j)
    (translation_entry : ∀ (v : EuclideanSpace ℂ L) (i : L), ρ ModularGroup.T v i=θ i*v i)
    (kernel : CongruenceSubgroup.Gamma N ≤ ρ.ker) : CongruenceMatrices (N := N) θ S := by
  let h := exists_congruence_descent ρ kernel
  exact { action := h.choose
          upper_coord := by simpa only [←reduction_translation N,h.choose_spec] using translation_entry
          inversion_coord := by simpa only [←reduction_inversion N,h.choose_spec] using inversion_entry }

end CatLib.CongruenceProjection
