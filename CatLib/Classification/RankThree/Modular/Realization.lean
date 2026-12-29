/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:16:40 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingMatrices
public import CatLib.Classification.Modular.MatrixCriteria

/-! # All jointly realizable matrix pairs of rank three

The three possible types are pointed, signed Ising and the even
sector at level five. The tests use only the two matrices. They
require neither a proposed ring nor an assumed duality or positivity.
-/

@[expose] public section
noncomputable section
open CatLib
namespace ModularData.IsCongruenceData
variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I}
    {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The two cases with invertible objects can be detected by dimensions.
The remaining fusion table is the even SU(2) table at level five. -/
theorem rankThree_vacuum (h : IsCongruenceData N dual one S d θ D γ) (hc : Fintype.card I = 3) :
    (∀ i, d i ^ 2 = 1) ∨
    (∃ e : Fin 3 ≃ I, e 0 = one ∧ d (e 1) = 1 ∧ d (e 2) ^ 2 = 2) ∨
    FusionTable.Relabels N (SlTwo.evenTable 5) := by
  rcases forall_or_exists_or_forall_isInvertibleLabel N dual one with all | ⟨g,x,hg,hgi,hx⟩ | core
  · exact .inl (fun i => h.dim_sq_of_invertible (all i))
  · obtain ⟨p,hp⟩ := (h.fusionRuleEquiv_su2Rule_two hc hg hgi hx).symm
    have u : p 0 = one := by
      obtain ⟨i,hi⟩ := p.surjective one
      have q := hp i 0 0
      rw [hi, h.N_one_left, ite_eq_left rfl] at q
      fin_cases i
      · exact hi
      · exact False.elim ((by decide : SlTwo.table 2 1 0 0 ≠ 1) q)
      · exact False.elim ((by decide : SlTwo.table 2 2 0 0 ≠ 1) q)
    have mul (i j : Fin 3) : d (p i) * d (p j) =
        ∑ k, (SlTwo.table 2 i j k : ℂ) * d (p k) := by
      rw [h.dim_mul_dim, ← Equiv.sum_comp p]
      simp only [hp]
    have f : d (p 2) = 1 := by
      apply mul_right_cancel₀ (h.pre.hd (p 1))
      rw [one_mul, mul, Fin.sum_univ_three]
      change (0:ℕ) * d (p 0) + (1:ℕ) * d (p 1) + (0:ℕ) * d (p 2) = _
      simp
    have s : d (p 1) ^ 2 = 2 := by
      rw [pow_two, mul, Fin.sum_univ_three]
      change (1:ℕ) * d (p 0) + (0:ℕ) * d (p 1) + (1:ℕ) * d (p 2) = _
      norm_num [f,u,h.pre.hd1]
    exact .inr (.inl ⟨(Equiv.swap 1 2).trans p, u, f, s⟩)
  · exact .inr (.inr ((h.fusionRuleEquiv_psu2Rule_two hc core).trans
      (FusionTable.relabels_reindex _ (evenLabels 2))))

end ModularData.IsCongruenceData

namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} {S : Matrix I I ℂ} {T : I → ℂ} {u : I}

/-- The Ising template in the order unit, fermion, spin. -/
def IsingEntries (e : Fin 3 ≃ I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop :=
  let d := S (e 0) (e 2)
  S (e 0) (e 1) = 1 ∧ d ^ 2 = 2 ∧
    (∀ i j, S (e i) (e j) = !![1,1,d;1,1,-d;d,-d,0] i j) ∧
      T (e 0) = 1 ∧ T (e 1) = -1 ∧ T (e 2) ^ 8 = -1

theorem IsingEntries.realizes {e : Fin 3 ≃ I} (h : IsingEntries e S T) :
    JointRealizable (e 0) S T :=
  (jointRealizable_ising_iff e h.1 h.2.1).mpr h.2.2

/-- Complete recognition of an arbitrary complex pair on three labels.
In the even case the seventh root is recovered by taking the fourth
power of the spin-one diagonal. -/
theorem jointRealizable_rankThree_iff [Fintype I] (hc : Fintype.card I = 3) :
    JointRealizable u S T ↔
      PointedEntries u S T ∨ (∃ e : Fin 3 ≃ I, e 0 = u ∧ IsingEntries e S T) ∨
      ∃ e : Fin 3 ≃ I, e 0 = u ∧ EvenEntries 5 e S T (T (e 1) ^ 4) := by
  classical
  constructor
  · intro m
    obtain ⟨C,c,b,r,f,hm,hu,hs,ht⟩ := m
    let := Fintype.ofEquiv I f
    obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
      (by decide : 0 < 3)
    have h := congruenceData r hm root
    have card : Fintype.card (SimpleClass C) = 3 := (Fintype.card_congr f).symm.trans hc
    have hd (i) : S u i = ribbonSimpleDimension r (f i) := by
      rw [← hs, hu, sMatrix_vacuum_over]
    have actual : JointRealizable u S T := ⟨C,c,b,r,f,hm,hu,hs,ht⟩
    rcases h.rankThree_vacuum card with hp | ⟨p,hp,ha,hx⟩ | hN
    · exact .inl (pointed_entries_of_dimensions r f hu hs actual hp)
    · let e := p.trans f.symm
      have eu : e 0 = u := f.symm_apply_eq.mpr (hp.trans hu.symm)
      have h₁ : S (e 0) (e 1) = 1 := by
        rw [eu, hd, show f (e 1) = p 1 from f.apply_symm_apply _, ha]
      have h₂ : S (e 0) (e 2) ^ 2 = 2 := by
        rw [eu, hd, show f (e 2) = p 2 from f.apply_symm_apply _, hx]
      exact .inr (.inl ⟨e,eu,h₁,h₂,(jointRealizable_ising_iff e h₁ h₂).mp (eu ▸ actual)⟩)
    · exact .inr (.inr (even_entries_of_relabels (k := 5) r f hu hs ht
        (by decide) (by decide) hN))
  · rintro (p | ⟨e,rfl,h⟩ | ⟨e,rfl,h⟩)
    · exact (jointRealizable_pointed_iff.mpr p).1
    · exact h.realizes
    · exact (h.realizes (by decide)).1

end CatLib.ModularDatum
