/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:57:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Simple
public import CatLib.Modular.WZW.TypeE8Letter
public import CatLib.Modular.WZW.ProbeRotation

/-! # Weight multiplicities of the E₈ adjoint simple

The 240 root lines and the eight zero-weight vertices give the complete
torus character of the specialized simple module.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType Finset QuantumGroup.E8Vector AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {k : ℕ} (hk : 2 ≤ k)
local notation "J" => Bool × Fin 120
local notation "V" => adjoint hk
local notation "M" => Weight.alcoveModule (V)

/-- Separate the zero weight, with multiplicity eight. -/
theorem graph_sum {A : Type*} [AddCommMonoid A] (f : (Fin 8 → ℤ) → A) :
    ∑ i, f (label i) = 8 • f 0 + ∑ j, f (step j) := by
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i => label i = 0)]
  refine congrArg₂ (· + ·) ?_ ?_
  · have e : (univ.filter fun i => label i = 0) = univ.image zeroVertex := by
      ext i
      simp [zero_vertices,eq_comm]
    rw [e,sum_image zero_injective.injOn]
    simp [zero_label]
  symm
  apply sum_bij (fun j _ => vertex j)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,by rw [vertex_label]; exact step_ne_zero j⟩
  · exact fun _ _ _ _ e => vertex_injective e
  · intro i hi
    have hn := (mem_filter.mp hi).2
    rw [zero_vertices] at hn
    rcases lt_or_ge i.val 120 with h|h
    · exact ⟨(true,⟨i.val,h⟩),mem_univ _,rfl⟩
    have hl : 128 ≤ i.val := by
      by_contra! he
      exact hn ⟨⟨i.val-120,by omega⟩,Fin.ext (by simp [zeroVertex]; omega)⟩
    exact ⟨(false,⟨247-i.val,by omega⟩),mem_univ _,Fin.ext (by simp [vertex]; omega)⟩
  · intro j _
    rw [vertex_label]

theorem adjoint_sum {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : (Fin 8 → ℤ) → A) :
    letI := (V).alcoveFintype
    ∑ i, f ((M).p.degree i) = 8 • f 0 + ∑ j, f (step j) := by
  let := (V).alcoveFintype
  let : Fintype (E8Adjoint.adjoint k).Index := inferInstanceAs (Fintype (Fin 248))
  exact (Weight.sum_degree_iso (t := E₈) (k := k) (adjointIso hk) f).trans (graph_sum f)

def adjointFiber (x : Fin 8 → ℤ) : Finset (M).Index :=
  letI := (V).alcoveFintype
  univ.filter (fun i => (M).p.degree i = x)

theorem mem_adjointFiber (x : Fin 8 → ℤ) (i : (M).Index) :
    i ∈ adjointFiber hk x ↔ (M).p.degree i = x := by simp [adjointFiber]

theorem adjoint_count (x : Fin 8 → ℤ) :
    (adjointFiber hk x).card = if x = 0 then 8 else if ∃ j, x = step j then 1 else 0 := by
  have e := adjoint_sum hk (fun d => if d = x then (1 : ℂ) else 0)
  let := (V).alcoveFintype
  have h : ((adjointFiber hk x).card : ℂ) =
      8 • (if 0 = x then 1 else 0) +
        ∑ j, if step j = x then 1 else 0 := by
    rw [← e,adjointFiber,← sum_filter]
    simp
  by_cases hz : x = 0
  · subst x
    norm_num [step_ne_zero] at h
    rw [ite_eq_left rfl]
    exact_mod_cast h
  rw [ite_eq_right hz]
  rw [ite_eq_right (Ne.symm hz),smul_zero,zero_add] at h
  split
  · rename_i he
    obtain ⟨j,rfl⟩ := he
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hn =>
      ite_eq_right (fun he => hn (step_injective he))),ite_eq_left rfl] at h
    exact_mod_cast h
  · rename_i he
    rw [sum_eq_zero (fun j _ => ite_eq_right (fun h => he ⟨j,h.symm⟩))] at h
    exact_mod_cast h

theorem adjoint_step_index (j : J) : ∃! i : (M).Index, (M).p.degree i = step j := by
  have h := adjoint_count hk (step j)
  rw [ite_eq_right (step_ne_zero j),ite_eq_left ⟨j,rfl⟩] at h
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  refine ⟨i,(mem_adjointFiber hk _ i).mp (by rw [hi];simp),fun y hy => ?_⟩
  have he := (mem_adjointFiber hk _ y).mpr hy
  rwa [hi,mem_singleton] at he

theorem adjoint_degree_iff (x : Fin 8 → ℤ) :
    x ∈ Set.range (M).p.degree ↔ x = 0 ∨ ∃ j, x = step j := by
  have h : x ∈ Set.range (M).p.degree ↔ (adjointFiber hk x).Nonempty :=
    exists_congr fun i => (mem_adjointFiber hk x i).symm
  rw [h,← card_pos,adjoint_count]
  split_ifs <;> simp_all

theorem adjoint_support (i : (M).Index) :
    (M).p.degree i = 0 ∨ ∃ j, (M).p.degree i = step j :=
  (adjoint_degree_iff hk _).mp ⟨i,rfl⟩

theorem adjoint_probe (a : Fin 8 → ℕ) :
    E₈.probeValue k (V).integrableModule a = 8 + ∑ j, y k a j := by
  let : Fintype (V).integrableModule.obj.Index := (V).alcoveFintype
  rw [E₈.probeValue_eq]
  refine (adjoint_sum hk (fun d => E₈.probePhase k a (E₈.dynkinCoordinates.symm d))).trans ?_
  have e := E₈.lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  have hz : E₈.probePhase k a 0 = 1 := map_one (weightExponential E₈.levelForm.form
    (E₈.shiftedLevel k) (E₈.shiftWeight a))
  rw [e,hz,nsmul_eq_mul,mul_one,Nat.cast_ofNat,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine congrArg (8 + ·) (sum_congr rfl fun j _ => congrArg (letter k a j + ·) ?_)
  change E₈.probePhase k a (E₈.dynkinCoordinates.symm (-eps j)) = _
  have h : E₈.dynkinCoordinates.symm (-eps j) = -E₈.dynkinCoordinates.symm (eps j) :=
    eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
  rw [h]
  exact map_inv (weightExponential E₈.levelForm.form (E₈.shiftedLevel k)
    (E₈.shiftWeight a)) (Multiplicative.ofAdd (E₈.dynkinCoordinates.symm (eps j)))

end CatLib.WZW.TypeE8
