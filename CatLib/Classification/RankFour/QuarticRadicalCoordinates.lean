/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:07:37 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticFourierIntegral
public import CatLib.Classification.RankFour.QuarticBiquadratic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Coordinates of the conjugates in ℚ(√2,√5)

The four ordinary embeddings distinguish the sign choices on the two
generators. Taking the three signed sums of the conjugates gives integral
coefficients in the radical basis, after multiplying the element by four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuarticBounds.Biquadratic
open IntermediateField
open scoped Classical

private def codes (i : Fin 4) : Bool × Bool := (decide (i=1 ∨ i=3),decide (i=2 ∨ i=3))

/-- Choose the ordering (+,+), (−,+), (+,−), (−,−) on the embeddings of
a biquadratic field, fixing the original identity embedding. -/
theorem radical_numbering (D u v : ℂ) (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ))
    (id₀ : ∀ z, τ 0 z=z) (dist : Function.Injective (fun i => τ i D))
    (mem : D ∈ adjoin ℚ {u,v})
    (su : ∀ i, τ i u=u ∨ τ i u= -u) (sv : ∀ i, τ i v=v ∨ τ i v= -v) :
    ∃ e : Equiv.Perm (Fin 4), e 0=0 ∧
      (∀ i, τ (e i) u=if i=0 ∨ i=2 then u else -u) ∧
      (∀ i, τ (e i) v=if i=0 ∨ i=1 then v else -v) := by
  let K : IntermediateField ℚ ℂ := adjoin ℚ {u,v}
  let flags (i : Fin 4) : Bool × Bool := (decide (τ i u≠u),decide (τ i v≠v))
  have eq_of_flags (z : ℂ) (hz : ∀ i,τ i z=z ∨ τ i z= -z) (i j : Fin 4)
      (h : decide (τ i z≠z)=decide (τ j z≠z)) : τ i z=τ j z := by
    by_cases hi : τ i z=z <;> by_cases hj : τ j z=z <;> simp_all
    exact ((hz i).resolve_left hi).trans ((hz j).resolve_left hj).symm
  have injective : Function.Injective flags := by
    intro i j h
    apply dist
    let f (i : Fin 4) := (τ i).toAlgHom.comp K.val
    have agree : f i=f j := adjoin_algHom_ext ℚ (by
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with hz|hz <;> subst z
      · exact eq_of_flags u su i j (congrArg Prod.fst h)
      · exact eq_of_flags v sv i j (congrArg Prod.snd h))
    exact DFunLike.congr_fun agree ⟨D,mem⟩
  let E := Equiv.ofBijective flags ((Fintype.bijective_iff_injective_and_card flags).mpr ⟨injective,by decide⟩)
  let J := Equiv.ofBijective codes (show Function.Bijective codes by decide)
  let e := J.trans E.symm
  have flag (i) : flags (e i)=codes i := E.apply_symm_apply _
  have fst (i) := congrArg Prod.fst (flag i)
  have snd (i) := congrArg Prod.snd (flag i)
  refine ⟨e,injective ((flag 0).trans (by simp [flags,codes,id₀])),?_,?_⟩
  · intro i
    have f := fst i
    change decide (τ (e i) u≠u) = decide (i=1 ∨ i=3) at f
    fin_cases i <;> simp_all <;> exact (su _).resolve_left f
  · intro i
    have f := snd i
    change decide (τ (e i) v≠v) = decide (i=2 ∨ i=3) at f
    fin_cases i <;> simp_all <;> exact (sv _).resolve_left f

/-- Integral radical coordinates of the four conjugates of a totally real
algebraic integer. The permutation action simultaneously permutes the
given roots and the two radicals. -/
theorem exists_radical_coordinates (a : Fin 4 → ℝ) (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ))
    (ρ : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Fin 4))
    (ai : ∀ i, IsIntegral ℤ (a i:ℂ))
    (ma : ∀ σ i, σ (a i:ℂ)=(a (ρ σ i):ℂ))
    (m₂ : ∀ σ i, σ (τ i (Real.sqrt 2:ℂ))=τ (ρ σ i) (Real.sqrt 2:ℂ))
    (m₅ : ∀ σ i, σ (τ i (Real.sqrt 5:ℂ))=τ (ρ σ i) (Real.sqrt 5:ℂ))
    (e : Equiv.Perm (Fin 4))
    (s₂ : ∀ i, τ (e i) (Real.sqrt 2:ℂ)=if i=0 ∨ i=2 then (Real.sqrt 2:ℂ) else -(Real.sqrt 2:ℂ))
    (s₅ : ∀ i, τ (e i) (Real.sqrt 5:ℂ)=if i=0 ∨ i=1 then (Real.sqrt 5:ℂ) else -(Real.sqrt 5:ℂ)) :
    ∃ v : Coordinates, ∀ i, v.conjugate i=a (e i) := by
  let u : ℂ := Real.sqrt 2
  let v : ℂ := Real.sqrt 5
  let w := u*v
  have hu : u^2=(2:ℤ) := by dsimp [u]; norm_cast; norm_num
  have hv : v^2=(5:ℤ) := by dsimp [v]; norm_cast; norm_num
  have hw : w^2=(10:ℤ) := by dsimp [w]; rw [mul_pow,hu,hv]; norm_num
  have signs {r : ℂ} {m : ℤ} (h : r^2=(m:ℂ)) (i) : τ i r=r ∨ τ i r= -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,h,map_intCast]
  have sf₂ : Squarefree (2:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have sf₅ : Squarefree (5:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have sf₁₀ : Squarefree (10:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have un : u≠0 := by intro z; norm_num [z] at hu
  have vn : v≠0 := by intro z; norm_num [z] at hv
  obtain ⟨b,bh⟩ := radical_fourier_integral 2 sf₂ u un hu _ _ ai (signs hu) ρ ma m₂
  obtain ⟨c,ch⟩ := radical_fourier_integral 5 sf₅ v vn hv _ _ ai (signs hv) ρ ma m₅
  obtain ⟨d,dh⟩ := radical_fourier_integral 10 sf₁₀ w (mul_ne_zero un vn) hw _ _ ai (signs hw) ρ ma
    (fun σ i => by simp only [w,u,v,map_mul,m₂,m₅])
  have ati : IsIntegral ℤ (∑ i,(a i:ℂ)) := IsIntegral.sum _ (fun i _ => ai i)
  obtain ⟨t,th⟩ := integer_of_fixed_complex ati (by
    intro σ; rw [map_sum]; simp only [ma]; exact Equiv.sum_comp (ρ σ) (fun i => (a i:ℂ)))
  have wreal : w=(Real.sqrt 10:ℂ) := by
    dsimp [w,u,v]
    rw [← Complex.ofReal_mul,← Real.sqrt_mul (by norm_num)]
    norm_num
  have dual (i) : τ (e i) w=if i=0 ∨ i=3 then w else -w := by
    fin_cases i <;> simp [w,u,v,map_mul,s₂,s₅]
  change (∀ i, τ (e i) u=if i=0 ∨ i=2 then u else -u) at s₂
  change (∀ i, τ (e i) v=if i=0 ∨ i=1 then v else -v) at s₅
  have wn := mul_ne_zero un vn
  rw [← Equiv.sum_comp e] at th bh ch dh
  simp only [Fin.sum_univ_four,s₂,s₅,dual] at th bh ch dh
  norm_num [CharZero.neg_eq_self_iff,un,vn,show w≠0 from wn] at bh ch dh
  rw [wreal] at dh
  dsimp only [u,v] at bh ch
  have T := congrArg Complex.re th
  have B := congrArg Complex.re bh
  have C := congrArg Complex.re ch
  have H := congrArg Complex.re dh
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.intCast_re,Complex.mul_re,
    Complex.intCast_im,Complex.ofReal_im,zero_mul,sub_zero] at T B C H
  refine ⟨⟨t,b,c,d⟩,?_⟩
  intro i
  fin_cases i <;> norm_num [Coordinates.conjugate] <;> linarith only [T,B,C,H]

end CatLib.RankFour.QuarticBounds.Biquadratic
