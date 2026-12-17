/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:20:02 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticRadicalCoordinates
public import CatLib.NumberTheory.EmbeddingAction

/-! # Pairing the four embeddings of the exceptional field

In a biquadratic field the nonidentity automorphism sending the identity
to the second embedding must interchange the other two embeddings.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Biquadratic
open IntermediateField
open scoped Classical

theorem fixes_biquadratic_square (σ : ℂ ≃ₐ[ℚ] ℂ) {x : ℂ}
    (hx : x ∈ adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}) : σ (σ x)=x := by
  let K : IntermediateField ℚ ℂ := adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}
  have onRad (y : ℝ) (n : ℤ) (h : y^2=n) : σ (σ (y:ℂ))=y := by
    have eq : (y:ℂ)^2=n := by exact_mod_cast h
    have square : (σ (y:ℂ))^2=(y:ℂ)^2 := by rw [← map_pow,eq,map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with same|neg
    · rw [same,same]
    · rw [neg,map_neg,neg,neg_neg]
  have eq : (σ.trans σ).toAlgHom.comp K.val=K.val := adjoin_algHom_ext ℚ (by
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with hz|hz <;> subst z
    · exact onRad _ 2 (by norm_num)
    · exact onRad _ 5 (by norm_num))
  exact DFunLike.congr_fun eq ⟨x,hx⟩

def pairedIndex : Fin 4 → Fin 4 := ![1,0,3,2]

theorem second_embedding_pairs (K : IntermediateField ℚ ℂ)
    (field : K=adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}) (D : ℂ) (dm : D∈K)
    (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (id₀ : ∀ x, τ 0 x=x)
    (dist : Function.Injective (fun i => τ i D)) (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (move : ∀ σ i (x : K), τ (ρ σ i) x=σ (τ i x))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ γ,Commute (ρ σ) (ρ γ)) :
    ∀ i (x : K), τ i (τ 1 (x:ℂ))=τ (pairedIndex i) x := by
  have starts (i) : ρ (τ i) 0=i := dist (by simpa only [id₀] using move (τ i) 0 ⟨D,dm⟩)
  let k := ρ (τ 1)
  have kzero : k 0=1 := starts 1
  have kone : k 1=0 := dist (by
    change τ (ρ (τ 1) 1) D=τ 0 D
    rw [move (τ 1) 1 ⟨D,dm⟩,id₀]; exact fixes_biquadratic_square (τ 1) (field ▸ dm))
  have free (i) : k i≠i := by
    obtain ⟨σ,rfl⟩ := transitive 0 i
    intro same
    have ab : k (ρ σ 0)=ρ σ (k 0) := Equiv.congr_fun (comm (τ 1) σ).eq 0
    have zero := (ρ σ).injective (ab.symm.trans same)
    simp [kzero] at zero
  have ktwo : k 2=3 := by
    have f := free 2
    have ne0 : k 2≠0 := kone ▸ k.injective.ne (by decide : (2:Fin 4)≠1)
    have ne1 : k 2≠1 := kzero ▸ k.injective.ne (by decide : (2:Fin 4)≠0)
    omega
  have kthree : k 3=2 := by
    have f := free 3
    have ne0 : k 3≠0 := kone ▸ k.injective.ne (by decide : (3:Fin 4)≠1)
    have ne1 : k 3≠1 := kzero ▸ k.injective.ne (by decide : (3:Fin 4)≠0)
    omega
  have pair (i) : k i=pairedIndex i := by
    fin_cases i
    exacts [kzero,kone,ktwo,kthree]
  intro i x
  have a := Equiv.congr_fun (comm (τ i) (τ 1)).eq 0
  change ρ (τ i) (ρ (τ 1) 0)=k (ρ (τ i) 0) at a
  rw [starts,starts] at a
  calc
    τ i (τ 1 x) = τ (ρ (τ i) 1) x := (move (τ i) 1 x).symm
    _ = τ (pairedIndex i) x := congrArg (fun l => τ l (x:ℂ)) (a.trans (pair i))

end CatLib.RankFour.QuarticBounds.Biquadratic
