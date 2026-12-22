/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:45:25 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicField

/-! # An upper bound of six on the rank in the cubic case -/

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
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
local notation "E" => field P →ₐ[ℚ] ℂ
variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (9:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include hs dim nw

theorem nine_columns (σ : (field P →ₐ[ℚ] ℂ) → ℂ ≃ₐ[ℚ] ℂ)
    (ext : ∀ (j : E) (x : field P), σ j x = j x) (i : L) :
    ∃ a b : ℤ, (∑ j, σ j (d i)) = 3 * a ∧ (∑ j, σ j (d i)^2) = 3 * b ∧
      0 < b ∧ 2 ≤ b + a^2 := by
  have int := pivotalDimension_isIntegral ℂ P i.rep
  obtain ⟨a,ha⟩ := nine_trace P hs dim nw σ ext (mem P i) int
  obtain ⟨b,hb⟩ := nine_trace P hs dim nw σ ext (pow_mem (mem P i) 2) (int.pow 2)
  simp only [map_pow] at hb
  have real (j : E) : ((σ j (d i)).re : ℂ) = σ j (d i) :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real P hs (σ j) _)
  have nz : d i ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := i.rep) (P.iso.app _)
  have pos : 0 < b := by
    have l : (∑ j, (σ j (d i)).re ^ 2) = 3 * (b:ℝ) := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum,Complex.ofReal_pow,real,hb,Complex.ofReal_mul,
        Complex.ofReal_ofNat,Complex.ofReal_intCast]
    have v : 0 < 3 * (b:ℝ) := by
      rw [← l]
      apply Finset.sum_pos _ ⟨(field P).val,Finset.mem_univ _⟩
      intro j _
      apply sq_pos_of_ne_zero
      intro z
      exact ((map_ne_zero (σ j)).mpr nz)
        ((real j).symm.trans (by simp [z]))
    exact_mod_cast (show (0:ℝ) < b by linarith)
  refine ⟨a,b,ha,hb,pos,?_⟩
  by_cases h : a = 0
  · have even := even_square_sum_of_zero (fun j => σ j (d i))
      (fun j => int.map (σ j).toRingHom.toIntAlgHom) (by simpa [h] using ha)
      (m := 3*b) (by simpa using hb)
    rw [h]
    omega
  have one := sq_pos_of_ne_zero h
  omega

/-- Every column contributes at least two to the sum of the normalized
second moments and the squared means. Orthogonality fixes this sum at twelve. -/
theorem nine_rank_le : Fintype.card (SimpleClass C) ≤ 6 := by
  choose σ ext using extend_complex_embedding (field P)
  have card : Fintype.card (E) = 3 := by rw [AlgHom.card,(nine_field P hs dim nw).2.1]
  let X (j : E) := (σ j).toRingHom.comp (pivotalCharacter P)
  have inj : Function.Injective X := by
    intro i j e
    apply adjoin_algHom_ext ℚ
    rintro x ⟨l,rfl⟩
    let y : field P := ⟨_,mem P l⟩
    apply (ext i y).symm.trans
    refine Eq.trans ?_ (ext j y)
    simpa [X,y] using DFunLike.congr_fun e (GrothendieckRing.of l.rep)
  choose a b ma mb pos low using nine_columns P hs dim nw σ ext
  have norm (j : E) : ∑ i : L, σ j (d i)^2 = 9 := by simpa [map_ofNat] using congrArg (σ j) dim
  have cross (j k : E) (ne : k ≠ j) : ∑ i : L, σ j (d i) * σ k (d i) = 0 := by
    have h := cross_character (X j) (X k)
    rw [ite_eq_right (inj.ne ne.symm)] at h
    simpa [X,sphericalDimension_galois_real P hs] using h
  have total : (∑ i, b i) = 9 := by
    have eq := congrArg (fun v : L → ℂ => ∑ i, v i) (funext mb)
    dsimp only at eq
    rw [Finset.sum_comm,← Finset.mul_sum] at eq
    simp only [norm,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
      Nat.cast_ofNat] at eq
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination -eq / 3
  have second : (∑ i, a i ^ 2) = 3 := by
    have v (j : E) : (∑ i : L, σ j (d i) * ∑ k, σ k (d i)) = 9 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ => cross j k)]
      simpa only [sq] using norm j
    have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => v j)
    rw [Finset.sum_comm, Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_ofNat] at eq
    simp_rw [← Finset.sum_mul,ma,← sq,mul_pow] at eq
    rw [← Finset.mul_sum] at eq
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination eq / 9
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
  rw [Finset.sum_add_distrib,total,second,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  omega

end CatLib.SmallGlobal
