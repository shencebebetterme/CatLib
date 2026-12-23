/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:48:58 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewGeneration
public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Separating translates of skew primitives by joint weights -/

public section
namespace CatLib.SkewGeneration
open Coalgebra Module Finset
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ι α : Type*} [Finite α]

/-- Project onto a chosen weight on the joint eigenvectors. No commutation
or diagonalizability assumption on the ambient space is required. -/
theorem weight_projection (T : ι → End k V) {χ : α → ι → k} (sep : Function.Injective χ)
    (a : α) : ∃ P : End k V, ∀ b : α, ∀ v : V, (∀ i, T i v = χ b i • v) →
      P v = if b = a then v else 0 := by
  let := Fintype.ofFinite α
  have aux (s : Finset α) : ∃ P : End k V, ∀ b : α, ∀ v : V, (∀ i, T i v = χ b i • v) →
      (b = a → P v = v) ∧ (b ∈ s → b ≠ a → P v = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert c s _ ih =>
      obtain ⟨P,hP⟩ := ih
      by_cases hc : c = a
      · refine ⟨P,fun b v hv => ⟨(hP b v hv).1,fun h ne => ?_⟩⟩
        exact (hP b v hv).2 ((mem_insert.mp h).resolve_left (hc ▸ ne)) ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (sep.ne (Ne.symm hc))
      refine ⟨(χ a i - χ c i)⁻¹ • (P ∘ₗ (T i - χ c i • LinearMap.id)),fun b v hv => ?_⟩
      simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        hv,← sub_smul,map_smul]
      constructor
      · rintro rfl
        rw [(hP _ v hv).1 rfl,inv_smul_smul₀ (sub_ne_zero.mpr hi)]
      · intro h ne
        rcases mem_insert.mp h with rfl | h
        · simp
        · rw [(hP _ v hv).2 h ne,smul_zero,smul_zero]
  obtain ⟨P,hP⟩ := aux univ
  refine ⟨P,fun b v hv => ?_⟩
  split
  · exact (hP b v hv).1 ‹_›
  · exact (hP b v hv).2 (mem_univ b) ‹_›

variable {B : Type*} [Ring B] [HopfAlgebra k B] {Γ : Type*}

/-- The common weight isolates a root direction. Contracting the coproduct
then isolates the translating grouplike. -/
theorem translates_independent (g : Γ → GroupLike k B) (inj : Function.Injective g)
    (X : α → B) (nz : ∀ a, X a ≠ 0) (o : α) (unit : X o = 1)
    (sk : ∀ a, a ≠ o → ∃ s t : GroupLike k B, IsSkewPrimitiveElem k s.val t.val (X a) ∧
      ∀ u, ∃ v, (g u) * t = g v)
    (T : ι → End k B) {χ : α → ι → k} (sep : Function.Injective χ)
    (act : ∀ a u i, T i ((g u).val * X a) = χ a i • ((g u).val * X a)) :
    LinearIndependent k (fun p : α × Γ => (g p.2).val * X p.1) := by
  have : Nontrivial B := Bialgebra.nontrivial k
  rw [linearIndependent_iff']
  rintro s c h ⟨a,u⟩ hu
  obtain ⟨P,hP⟩ := weight_projection T sep a
  have proj (b : α) (v : Γ) := hP b _ (act b v)
  have aux : ∃ L : End k B, ∀ v : Γ,
      L ((g v).val * X a) = if v = u then (g v).val * X a else 0 := by
    by_cases e : a = o
    · subst a
      refine ⟨contractLeft B (groupLikeDelta (g u)).ofConv ∘ₗ comul,fun v => ?_⟩
      rw [unit,mul_one,LinearMap.comp_apply,(g v).isGroupLikeElem_val.comul_eq_tmul_self,
        contractLeft_tmul,groupLikeDelta_apply,inj.eq_iff]
      split <;> simp
    obtain ⟨r,t,hr,ht⟩ := sk a e
    refine ⟨P ∘ₗ contractLeft B (groupLikeDelta (g u * r)).ofConv ∘ₗ comul,fun v => ?_⟩
    obtain ⟨w,hw⟩ := ht v
    have kill : P (g w).val = 0 := by simpa [unit,Ne.symm e] using proj o w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Bialgebra.comul_mul,
      (g v).isGroupLikeElem_val.comul_eq_tmul_self,hr.comul_eq_tmul_add_tmul,mul_add,
      Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,map_add,
      contractLeft_tmul,contractLeft_tmul,← GroupLike.val_mul,← GroupLike.val_mul,hw,
      map_add,map_smul,map_smul,kill,smul_zero,add_zero,proj,groupLikeDelta_apply,
      mul_left_inj,inj.eq_iff]
    by_cases hv : v = u <;> simp [hv]
  obtain ⟨L,hL⟩ := aux
  have eq := congrArg (L ∘ₗ P) h
  rw [map_sum,Finset.sum_eq_single_of_mem (a,u) hu] at eq
  · simp only [map_smul,LinearMap.comp_apply,proj,hL,ite_true,map_zero] at eq
    exact (smul_eq_zero.mp eq).resolve_right (fun z => nz a
      ((g u).isGroupLikeElem_val.isUnit.mul_right_eq_zero.mp z))
  · rintro ⟨b,v⟩ _ ne
    rw [map_smul,LinearMap.comp_apply,proj]
    by_cases e : b = a
    · subst b
      have hv : v ≠ u := by rintro rfl; contradiction
      simp [hL,hv]
    · simp [e]

theorem injOn_span_of_independent {W : Type*} [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (v : Γ → V) (h : LinearIndependent k (f ∘ v)) :
    Set.InjOn f (Submodule.span k (Set.range v)) := by
  intro x hx y hy he
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  rw [← Finsupp.linearCombination_apply] at ha hb
  rw [← ha,← hb,Finsupp.apply_linearCombination,Finsupp.apply_linearCombination] at he
  rw [← ha,← hb,(linearIndependent_iff_injective_finsuppLinearCombination.mp h) he]

end CatLib.SkewGeneration
