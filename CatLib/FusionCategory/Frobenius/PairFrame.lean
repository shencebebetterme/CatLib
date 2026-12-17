/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:36:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleBoundary

/-! # A spanning family with equations supported on pairs

The vectors will be the local primitives in homogeneous coordinates.
Each equation can see at most two vectors. If every vector violates
some equation, every index outside a basis must have a private basis
coordinate. At the odd rank bound this leaves just one unpaired index.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]


structure PairFrame (v : α → E) (F : α → α → E →ₗ[ℂ] V) where
  I : Type
  a : I → α
  b : I → α
  z : α
  many : ∀ i j : I, ∃ k : I, k ≠ i ∧ k ≠ j
  ai : Function.Injective a
  bi : Function.Injective b
  ab : ∀ i j, a i ≠ b j
  az : ∀ i, a i ≠ z
  bz : ∀ i, b i ≠ z
  cover : ∀ x, x = z ∨ (∃ i, x = a i) ∨ (∃ i, x = b i)
  rel : ∀ i, ∃ c d : ℂ, c ≠ 0 ∧ v (a i) = c • v (b i) + d • v z
  active : ∀ i, F (a i) (b i) (v (a i)) ≠ 0
  total : Submodule.span ℂ (insert (v z) (Set.range (v ∘ b))) = ⊤

theorem pairFrame [Fintype α] [FiniteDimensional ℂ E] (v : α → E)
    (F : α → α → E →ₗ[ℂ] V)
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (bad : ∀ i, ∃ j, F i j (v i) ≠ 0)
    (dim : Fintype.card α + 1 = 2 * finrank ℂ E) (size : 7 ≤ Fintype.card α) :
    Nonempty (PairFrame v F) := by
  obtain ⟨κ,t,inj,sp,ind⟩ := exists_linearIndependent' ℂ v
  let _ := Fintype.ofInjective t inj
  let I := ↥((Set.range t)ᶜ)
  let _ : Fintype I := inferInstanceAs (Fintype ↥((Set.range t)ᶜ))
  let a : I → α := Subtype.val
  have ai : Function.Injective a := Subtype.val_injective
  have disj (i : I) (k : κ) : a i ≠ t k := fun e => i.property ⟨k,e.symm⟩
  have expand (i : I) : ∃ c : κ → ℂ, ∑ k, c k • v (t k) = v (a i) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ t)).mp
    rw [sp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using expand
  have hit (i : I) : ∃ k, F (a i) (t k) (v (a i)) ≠ 0 := by
    obtain ⟨j,h⟩ := bad (a i)
    by_cases m : j ∈ Set.range t
    · obtain ⟨k,rfl⟩ := m
      exact ⟨k,h⟩
    apply False.elim
    apply h
    rw [← hc i,map_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [map_smul,support _ _ _ (disj i k).symm (fun e => m ⟨k,e⟩),smul_zero]
  choose p hp using hit
  have calcF (i j : I) : F (a i) (t (p i)) (v (a j)) =
      c j (p i) • F (a i) (t (p i)) (v (t (p i))) := by
    rw [← hc j,map_sum,Finset.sum_eq_single (p i),map_smul]
    · intro k _ ne
      rw [map_smul,support _ _ _ (disj i k).symm (inj.ne ne),smul_zero]
    · simp
  have nz (i : I) := smul_ne_zero_iff.mp ((calcF i i) ▸ hp i :
      c i (p i) • F (a i) (t (p i)) (v (t (p i))) ≠ 0)
  have other {i j : I} (ne : j ≠ i) : c j (p i) = 0 := by
    have h := (calcF i j).symm.trans (support _ _ _ (ai.ne ne) (disj j _))
    exact (smul_eq_zero.mp h).resolve_right (nz i).2
  have pi : Function.Injective p := by
    intro i j e
    by_contra ne
    exact (nz i).1 (e.symm ▸ other ne)
  have l := ind.fintype_card_le_finrank
  have card : Fintype.card I = Fintype.card α - Fintype.card κ := by
    unfold I
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj]
  have bound := Fintype.card_le_of_injective p pi
  have eq : Fintype.card κ = finrank ℂ E := by omega
  have one : Fintype.card ↥((Set.range p)ᶜ) = 1 := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective pi]
    omega
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp one
  have cover (k : κ) : k = z.val ∨ ∃ i, k = p i := by
    by_cases m : k ∈ Set.range p
    · obtain ⟨i,rfl⟩ := m
      exact .inr ⟨i,rfl⟩
    · exact .inl (congrArg Subtype.val (hz ⟨k,m⟩))
  have pz (i : I) : p i ≠ z.val := fun e => z.property ⟨i,e⟩
  refine ⟨⟨I,a,t ∘ p,t z.val,?_,ai,inj.comp pi,fun i j => disj i _,fun i => disj i _,
    fun i => inj.ne (pz i),?_,?_,hp,?_⟩⟩
  · intro i j
    have h : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
      rw [Finset.card_univ]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨k,by simpa using hk⟩
  · intro x
    by_cases m : x ∈ Set.range t
    · obtain ⟨k,rfl⟩ := m
      rcases cover k with e|⟨i,rfl⟩
      · exact .inl (congrArg t e)
      exact .inr (.inr ⟨i,rfl⟩)
    exact .inr (.inl ⟨⟨x,m⟩,rfl⟩)
  · intro i
    refine ⟨c i (p i),c i z.val,(nz i).1,?_⟩
    rw [← hc i]
    have h := Finset.sum_subset (Finset.subset_univ ({p i,z.val} : Finset κ))
      (f := fun k => c i k • v (t k)) (by
        intro k _ hk
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
        rcases cover k with e|⟨j,rfl⟩
        · exact (hk.2 e).elim
        rw [other (show i ≠ j from fun e => hk.1 (congrArg p e.symm)),zero_smul])
    rw [← h,Finset.sum_pair (pz i)]; rfl
  · apply top_unique
    rw [← ind.span_eq_top_of_card_eq_finrank' eq]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    rcases cover k with e|⟨i,rfl⟩
    · subst k; exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨i,rfl⟩

end CatLib.Frobenius.Boundary
