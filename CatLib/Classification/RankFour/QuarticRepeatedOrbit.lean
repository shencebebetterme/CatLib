/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:48:04 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticOrbitCorrection

/-! # The repeated-root quartic conjugate estimate

A transitive orbit of four embeddings with a repeated value and a
strictly subunit conjugate has precisely two values, each repeated twice
when the total norm is one or four. Their invariant sum is an integer.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

theorem correction_of_repeated_orbit (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j)
    (α : Fin 4 → ℝ) (int : ∀ i, IsIntegral ℤ (α i:ℂ)) (repeated : ¬Function.Injective α)
    (move : ∀ σ i, σ (α i:ℂ) = (α (ρ σ i):ℂ))
    (pos : ∀ i, 0<α i) (small : α 0<1) (norm : ∏ i, α i=1 ∨ ∏ i, α i=4) :
    (∑ i : Fin 3, weight (α i.succ)) < 17/20 := by
  have varies : ∃ j, α j≠α 0 := by
    by_contra! all
    simp_rw [all] at norm
    have power := pow_lt_one₀ (pos 0).le small (by decide : 4≠0)
    simp at norm
    rcases norm with h | h <;> nlinarith only [power,h]
  obtain ⟨j,hj⟩ := varies
  have multiple : ∃ u v, α u=α v ∧ u≠v := by
    by_contra! no
    exact repeated (fun _ _ h => no _ _ h)
  obtain ⟨u,v,uv,ne⟩ := multiple
  obtain ⟨σ,uz⟩ := transitive u 0
  let i := ρ σ v
  have same₀ : α i=α 0 := by
    apply Complex.ofReal_injective
    rw [← uz,← move,← move,uv]
  have i0 : i≠0 := fun h => ne ((ρ σ).injective (uz.trans h.symm))
  obtain ⟨τ,tj⟩ := transitive 0 j
  let k := ρ τ i
  have same₁ : α k=α j := by
    apply Complex.ofReal_injective
    have h := congrArg τ (congrArg Complex.ofReal same₀)
    rw [move,move,tj] at h
    exact h
  have kj : k≠j := fun h => i0 ((ρ τ).injective (h.trans tj.symm))
  have j0 : j≠0 := fun h => hj (congrArg α h)
  have k0 : k≠0 := fun h => hj (same₁.symm.trans (congrArg α h))
  have ji : j≠i := fun h => hj ((congrArg α h).trans same₀)
  have ki : k≠i := fun h => hj (same₁.symm.trans ((congrArg α h).trans same₀))
  let f : Fin 4 → Fin 4 := ![0,i,j,k]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f,Ne.symm i0,Ne.symm j0,Ne.symm k0,
      Ne.symm ji,Ne.symm ki,Ne.symm kj]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have idx (l) : α l=α 0 ∨ α l=α j := by
    obtain ⟨v,rfl⟩ := e.surjective l
    fin_cases v
    exacts [Or.inl rfl, Or.inl same₀, Or.inr rfl, Or.inr same₁]
  have isint := (int 0).add (int j)
  obtain ⟨t,ht⟩ := integer_of_fixed_complex isint (by
    intro g
    rw [map_add,move,move]
    have neq : α (ρ g 0) ≠ α (ρ g j) := by
      intro same
      apply hj
      apply Complex.ofReal_injective
      apply g.injective
      rw [move,move,same]
    rcases idx (ρ g 0) with a|a <;> rcases idx (ρ g j) with b|b <;> rw [a,b] at neq ⊢ <;>
      first | exact add_comm .. | exact (neq rfl).elim)
  have tr : (t:ℝ)=α 0+α j := by exact_mod_cast ht
  have product := Equiv.prod_comp e α
  rw [Fin.prod_univ_four] at product
  change α 0*α i*α j*α k=_ at product
  rw [same₀,same₁] at product
  have mul : α 0*α j=1 ∨ α 0*α j=2 := by
    rcases norm with one|four
    · left; nlinarith only [product.trans one,mul_pos (pos 0) (pos j),sq_nonneg (α 0*α j-1)]
    · right; nlinarith only [product.trans four,mul_pos (pos 0) (pos j),sq_nonneg (α 0*α j-2)]
  have bound : weight (α 0)+2*weight (α j)<17/20 := by
    have traceGap (n : ℝ) (hn : 1≤n) (eq : α 0*α j=n) : n+1<α 0+α j := by
      apply (mul_lt_mul_iff_left₀ (pos 0)).mp
      nlinarith only [mul_pos (sub_pos.mpr small) (sub_pos.mpr (small.trans_le hn)),eq]
    have lower (m : ℤ) (h : (m:ℝ)<α 0+α j) : (m:ℝ)+1≤α 0+α j := by
      have le : m+1≤t := by
        have : m<t := by exact_mod_cast h.trans_eq tr.symm
        omega
      exact_mod_cast (show (m:ℝ)+1≤(t:ℝ) by exact_mod_cast le).trans_eq tr
    have target := quadratic_conjugate_correction (y := α j) (pos 0) small.le
    change (α 0/3+1/2)^2/((α 0)^2+1)+2*((α j/3+1/2)^2/((α j)^2+1))<_
    rcases mul with one|two
    · have h := lower 2 (by norm_num; linarith only [traceGap 1 le_rfl one])
      norm_num at h
      convert target (by linarith only [h]) (Or.inl one) using 1; ring
    · have h := lower 3 (by norm_num; linarith only [traceGap 2 (by norm_num) two])
      norm_num at h
      convert target (by linarith only [h]) (Or.inr ⟨two,by linarith only [h]⟩) using 1; ring
  have perm := Equiv.sum_comp e (fun i => weight (α i))
  rw [Fin.sum_univ_four] at perm
  change weight (α 0)+weight (α i)+weight (α j)+weight (α k)=_ at perm
  rw [same₀,same₁,Fin.sum_univ_succ] at perm
  linarith only [perm,bound]

end CatLib.RankFour.QuarticBounds.Outside


