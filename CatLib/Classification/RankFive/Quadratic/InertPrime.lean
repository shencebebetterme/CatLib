/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:45 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Reduction
public import CatLib.Classification.RankFive.Quadratic.Complement

/-! # The inert prime three and pairs of quadratic rows -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

/-- At an inert prime of discriminant 5 or 8, divisibility of
a norm by 3 implies its divisibility by 9. -/
private theorem inert_norm_dvd {c a b n : ℤ} (disc : c = 5 ∨ c = 8)
    (eq : 4 * n = a^2 - c*b^2) (div : 3 ∣ n) : 9 ∣ n := by
  have test : ∀ i j : Fin 3, (i.val^2+j.val^2)%3 = 0 →
      i.val = 0 ∧ j.val = 0 := by decide +kernel
  have s : (a^2+b^2)%3 = 0 := by rcases disc with rfl|rfl <;> omega
  have u : ((a % 3)^2+(b % 3)^2)%3 = 0 := by
    rw [pow_two,pow_two,Int.add_emod,← Int.mul_emod,← Int.mul_emod,← Int.add_emod,← pow_two,← pow_two]
    exact s
  have v : ((a%3).toNat^2+(b%3).toNat^2)%3 = 0 := by
    exact_mod_cast (show (((a%3).toNat:ℤ)^2+((b%3).toNat:ℤ)^2)%3 = 0 by
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]; exact u)
  have h := test ⟨_,show (a%3).toNat < 3 by omega⟩ ⟨_,show (b%3).toNat < 3 by omega⟩ v
  obtain ⟨x,rfl⟩ := (show 3 ∣ a by simp only at h; omega)
  obtain ⟨y,rfl⟩ := (show 3 ∣ b by simp only at h; omega)
  rw [mul_pow,mul_pow] at eq
  rcases disc with rfl|rfl <;> omega
variable {χ ρ η : GrothendieckRing C →+* ℂ}

/-- Orthogonality computes the product of two row differences
against a common third row. -/
theorem row_product (a : χ ≠ ρ) (b : χ ≠ η) (t : ρ ≠ η)
    (x : ∀ i : I, conj (χ (of i.rep)) = χ (of i.rep))
    (z : ∀ i : I, conj (η (of i.rep)) = η (of i.rep)) :
    ∑ i : I, (χ (of i.rep) - ρ (of i.rep)) * (χ (of i.rep) - η (of i.rep)) =
      dualCodegree χ := by
  have xx := cross_character χ χ
  have xz := cross_character χ η
  have yx := cross_character ρ χ
  have yz := cross_character ρ η
  simp only [x,z,ite_true,ite_eq_right a.symm,ite_eq_right b,ite_eq_right t]
    at xx xz yx yz
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,xx,xz,yx,yz,sub_zero]

omit [Fintype I] in
theorem row_real (h : isIntegralRow χ) (i : I) : conj (χ (of i.rep)) = χ (of i.rep) := by
  obtain ⟨z,hz⟩ := h i
  rw [hz,map_intCast]

theorem integral_eval (h : isIntegralRow χ) (X : C) : ∃ z : ℤ, χ (of X) = z := by
  choose z hz using h
  refine ⟨∑ i : I, (Module.finrank ℂ (i.rep ⟶ X):ℤ) * z i,?_⟩
  rw [of_eq_sum_simples ℂ X]
  simp only [map_sum,map_mul,map_intCast,hz,zsmul_eq_mul,Int.cast_sum,Int.cast_mul]

namespace Frame
variable {S : Frame C} {M : Ideal (integralClosure ℤ ℂ)}

theorem inert_product (S : Frame C) (disc : S.c = 5 ∨ S.c = 8)
    (red : SameReduction M χ ρ) (under : M.under ℤ = Ideal.span {(3:ℤ)})
    (int : isIntegralRow χ) (mem : ∀ i : I, ρ (of i.rep) ∈ K)
    (i : I) :
    ∃ w : ℤ, (χ (of i.rep) - ρ (of i.rep)) *
        (χ (of i.rep) - S.τ (ρ (of i.rep))) = 9 * w := by
  let x := χ (of i.rep) - ρ (of i.rep)
  obtain ⟨z,e⟩ := int i
  have xm : x ∈ K := (K).sub_mem (e.symm ▸ (K).intCast_mem _) (mem i)
  have xi : IsIntegral ℤ x :=
    (grothendieck_character_isIntegral _ _).sub (grothendieck_character_isIntegral _ _)
  have y : S.τ x = χ (of i.rep) - S.τ (ρ (of i.rep)) := by
    rw [show x = _ - _ from rfl,map_sub,e,map_intCast]
  obtain ⟨_,n,_,hn⟩ := quadratic_trace_norm_integers (K) S.pair xm xi
  obtain ⟨a,b,ha,hb,_⟩ := S.coords xm xi
  have sq : (Real.sqrt S.c:ℂ)^2 = (S.c:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg S.c)
  have h : 4 * n = a^2 - (S.c:ℤ) * b^2 := by
    suffices 4 * (n:ℂ) = (a:ℂ)^2 - (S.c:ℂ) * (b:ℂ)^2 by exact_mod_cast this
    rw [ha,hn,←sq,mul_comm _ ((b:ℂ)^2),←mul_pow,← hb]
    ring
  have v : 3 ∣ n := red.dvd (p:=3) under i.rep
    (xi.map (S.τ.toRingHom.toIntAlgHom)) hn.symm
  obtain ⟨w,hw⟩ := inert_norm_dvd (by exact_mod_cast disc) h v
  exact ⟨w,by rw [← y,show χ _ - ρ _ = x from rfl,← hn,hw]; push_cast; rfl⟩
theorem inert_partner (S : Frame C) (disc : S.c = 5 ∨ S.c = 8)
    (red : SameReduction M χ ρ) (under : M.under ℤ = Ideal.span {(3:ℤ)})
    (int : isIntegralRow χ) {f : ℕ} (hf : dualCodegree χ = f) (small : ¬ 9 ∣ f)
    (mem : ∀ i : I, ρ (of i.rep) ∈ K)
    (pair : ∀ i : I, S.τ (ρ (of i.rep)) = η (of i.rep))
    (a : χ ≠ ρ) (b : χ ≠ η) (t : ρ ≠ η) : False := by
  have r (i : I) : conj (η (of i.rep)) = η (of i.rep) := by
    rw [← pair]
    exact dimensionField_conjugates_real C ⟨_,mem i⟩ S.σ
  choose w h using S.inert_product disc red under int mem
  simp only [pair] at h
  have e := row_product a b t (row_real int) r
  simp only [h,← Finset.mul_sum,hf] at e
  apply small
  exact_mod_cast (show (9:ℤ) ∣ (f:ℤ) from ⟨∑ i, w i,by exact_mod_cast e.symm⟩)

end Frame

namespace Frame
variable {S : Frame C} {M : Ideal (integralClosure ℤ ℂ)}
variable [Fintype (GrothendieckRing C →+* ℂ)]

theorem rest_partner (S : Frame C) (disc : S.c = 5 ∨ S.c = 8)
    (m : M.IsPrime) (under : M.under ℤ = Ideal.span {(3:ℤ)}) (a : χ ∈ S.rest)
    (int : isIntegralRow χ) {f : ℕ} (hf : dualCodegree χ = f) (div : 3 ∣ f) (small : ¬ 9 ∣ f) :
    ∃ ρ ∈ S.rest, ρ ≠ χ ∧ SameReduction M χ ρ := by
  obtain ⟨ρ,ne,r⟩ := exists_sameReduction_of_nat (rowEquiv S.rank) m (p:=3) under χ hf div
  obtain ⟨x,y⟩ := S.mem_rest.mp a
  have mem (i : I) : d (of i.rep) ∈ K := by rw [perron_entry]; exact S.entry_mem i
  refine ⟨ρ,S.mem_rest.mpr ⟨?_,?_⟩,ne,r⟩
  · rintro rfl
    exact S.inert_partner disc r under int hf small mem (fun _ => rfl) x y S.distinct.symm
  · rintro rfl
    exact S.inert_partner disc r under int hf small
      (fun i => (trace_conjugate S.pair (mem i)).1)
      (fun i => (trace_conjugate S.pair (mem i)).2) y x S.distinct

end Frame

end CatLib.RankFive.Quadratic
