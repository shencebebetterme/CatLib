/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:59:51 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.TypeBSpectrum
public import CatLib.Models.WZW.Fields.TypeBCoordinates

/-! # Both spin labels of the odd orthogonal level-two alcove

Tensoring by the vector connects the two spin weights and has a
loop at each. The dimension inequalities in both directions force
equality. Counting their squared dimensions alongside the neutral
sector proves exhaustion of the alcove.

The classification follows quantum-topology 4934c65, R1096,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB.LevelTwo
open CategoryTheory DynkinType Corner Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Weight (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "P" => spin hn (k := 2) (by decide)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)

/-- The second spin weight is the sum of the spin and vector weights. -/
def spinVector : L :=
  ⟨(P).val + (V).val,by
    simp [level,Pi.add_apply,mul_add,Finset.sum_add_distrib,spin,vector,
      Pi.single_apply,comark,spinNode,show n-1+1 = n by omega]⟩

theorem spin_ne : (P) ≠ spinVector hn := by
  intro h
  have e := congrFun (congrArg Subtype.val h) i₀
  simp [spinVector,vector] at e

theorem spinVector_dim : (spinVector hn).qdim = Real.sqrt (2*n+1 : ℝ) := by
  have edge : mult (V) (P) (spinVector hn) ≠ 0 := by
    apply shift_mult hn _ _ _ (true,i₀)
    rw [← vector_degree hn (k := 2) (by decide) (i₀) rfl]
    ext i
    simp [Weight.degree,spinVector]
  have l : Hits (V) (P) {P,spinVector hn} := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · rw [mult_ne,vector_verlinde_self]
      simp [spin]
    rwa [mem_singleton.mp h]
  have r : Hits (V) (spinVector hn) {P,spinVector hn} := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · rwa [mult_reciprocity,vector_charge]
    rw [mem_singleton.mp h,mult_ne,vector_verlinde_self]
    simp [spinVector,spin]
  have a := l.le
  have b := r.le
  rw [mass,sum_pair (spin_ne hn),vector_two] at a b
  rw [← spin_two hn]
  linarith

def spins : Fin 2 ↪ L where
  toFun := ![P,spinVector hn]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [spin_ne,Ne.symm (spin_ne hn)]

theorem spin_dim (i : Fin 2) : (spins hn i).qdim = Real.sqrt (2*n+1 : ℝ) := by
  fin_cases i
  · exact spin_two hn
  exact spinVector_dim hn

theorem spin_parity (i : Fin 2) : value (R) (spins hn i) = -1 := by
  fin_cases i
  · exact phase_spin hn (by decide)
  change value (R) (spinVector hn) = -1
  rw [phase_vector]
  simp [spinVector,spin,vector,spinNode,Fin.ext_iff,show n-1 ≠ 0 by omega]

theorem spins_apart (i : Fin 2) : spins hn i ∉ Set.range (spectrum hn).rows := by
  rw [← (spectrum hn).parity (vector_sector hn _) (phase_self hn _) (vector_charge hn _)
    (by simp [left_block]),spin_parity]
  norm_num

def allRows : ((Fin 2 ⊕ Fin n) ⊕ Fin 2) ↪ L where
  toFun := Sum.elim (spectrum hn).rows (spins hn)
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl ((spectrum hn).rows.injective e)
    · exact (spins_apart hn j ⟨i,e⟩).elim
    · exact (spins_apart hn i ⟨j,e.symm⟩).elim
    exact congrArg Sum.inr ((spins hn).injective e)

theorem allRows_surjective : Function.Surjective (allRows hn) := by
  have total : ∑ a, (allRows hn a).qdim ^ 2 = ∑ x : L, x.qdim ^ 2 := by
    have eq := global_dim hn
    rw [fusionGlobalFPDim_numbering ℂ (quantumModel (T) 2).labels] at eq
    simp_rw [quantumModel_fpDim] at eq
    rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
    have l (i : Fin 2) : (allRows hn (.inl (.inl i))).qdim = 1 := points_dim hn i
    have m (i : Fin n) : (allRows hn (.inl (.inr i))).qdim = 2 :=
      gamma_dim hn (i.val+1) (by omega) (by omega)
    have r (i : Fin 2) : (allRows hn (.inr i)).qdim ^ 2 = 2*n+1 := by
      change (spins hn i).qdim ^ 2 = _
      rw [spin_dim,Real.sq_sqrt (by positivity)]
    simp [l,m,r]
    ring
  intro x
  by_contra ne
  have out : x ∉ univ.image (allRows hn) := by simpa using ne
  have le := sum_le_sum_of_subset_of_nonneg (f := fun x : L => x.qdim ^ 2)
    (subset_univ (insert x (univ.image (allRows hn)))) (fun i _ _ => sq_nonneg _)
  rw [sum_insert out,sum_image (allRows hn).injective.injOn,total] at le
  exact (not_lt_of_ge le) (lt_add_of_pos_left _ (pow_pos x.qdim_pos _))

/-- The two invertibles, the n vector-sector simples of dimension two
and the two spin objects, in that order. -/
def labels : ((Fin 2 ⊕ Fin n) ⊕ Fin 2) ≃ SimpleClass (W (T) 2) :=
  (Equiv.ofBijective _ ⟨(allRows hn).injective,allRows_surjective hn⟩).trans
    (quantumModel (T) 2).labels

end CatLib.WZW.TypeB.LevelTwo
