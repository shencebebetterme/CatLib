/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:14:36 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFSimple
public import CatLib.Modular.WZW.ProbeRotation

/-! # Weight multiplicities and torus character of the F₄ vector module

The simple module has 24 short-root lines and a two-dimensional
zero-weight space. The formula for sums over its chosen homogeneous
basis transports all multiplicities from the graph model at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType Finset QuantumGroup.F4Vector AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 12
local notation "V" => vector hk
local notation "M" => Weight.alcoveModule (V)

/-- The contribution of the two zero vertices is displayed separately. -/
theorem graph_sum {A : Type*} [AddCommMonoid A] (f : (Fin 4 → ℤ) → A) :
    ∑ i, f (label i) = f 0 + f 0 + ∑ j, f (step j) := by
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i => label i = 0)]
  congr 1
  · have e : (univ.filter fun i => label i = 0) = ({12,13} : Finset (Fin 26)) := by
      ext i
      simp [zero_vertices]
    rw [e,sum_pair (by decide), (zero_vertices 12).mpr (Or.inl rfl),
      (zero_vertices 13).mpr (Or.inr rfl)]
  choose p hp using step_in_graph
  symm
  apply sum_bij (fun j _ => p j)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,by rw [hp];exact step_ne_zero j⟩
  · intro i _ j _ e
    exact step_injective ((hp i).symm.trans ((congrArg label e).trans (hp j)))
  · intro i hi
    have hn := (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := (graph_weights i).resolve_left hn
    exact ⟨j,mem_univ _,label_unique _ _ hn ((hp j).trans hj.symm)⟩
  · intro j _
    exact congrArg f (hp j).symm

theorem vector_sum {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : (Fin 4 → ℤ) → A) :
    letI := (V).alcoveFintype
    ∑ i, f ((M).p.degree i) = f 0 + f 0 + ∑ j, f (step j) := by
  let := (V).alcoveFintype
  let : Fintype (F4Short.module26 k).Index := inferInstanceAs (Fintype (Fin 26))
  exact (Weight.sum_degree_iso (t := F₄) (k := k) (vectorIso hk) f).trans (graph_sum f)

def vectorFiber (x : Fin 4 → ℤ) : Finset (M).Index :=
  letI := (V).alcoveFintype
  univ.filter (fun i => (M).p.degree i = x)

theorem mem_vectorFiber (x : Fin 4 → ℤ) (i : (M).Index) :
    i ∈ vectorFiber hk x ↔ (M).p.degree i = x := by simp [vectorFiber]

theorem vector_count (x : Fin 4 → ℤ) :
    (vectorFiber hk x).card = if x = 0 then 2 else if ∃ j, x = step j then 1 else 0 := by
  have e := vector_sum hk (fun d => if d = x then (1 : ℂ) else 0)
  let := (V).alcoveFintype
  have h : ((vectorFiber hk x).card : ℂ) =
      (if 0 = x then 1 else 0) + (if 0 = x then 1 else 0) +
        ∑ j, if step j = x then 1 else 0 := by
    rw [← e,vectorFiber,← sum_filter]
    simp
  by_cases hz : x = 0
  · subst x
    norm_num [step_ne_zero] at h
    rw [ite_eq_left rfl]
    exact_mod_cast h
  rw [ite_eq_right hz]
  rw [ite_eq_right (Ne.symm hz),zero_add,zero_add] at h
  split
  · rename_i he
    obtain ⟨j,rfl⟩ := he
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hn =>
      ite_eq_right (fun he => hn (step_injective he))),ite_eq_left rfl] at h
    exact_mod_cast h
  · rename_i he
    rw [sum_eq_zero (fun j _ => ite_eq_right (fun h => he ⟨j,h.symm⟩))] at h
    exact_mod_cast h

theorem vector_step_index (j : J) : ∃! i : (M).Index, (M).p.degree i = step j := by
  have h := vector_count hk (step j)
  rw [ite_eq_right (step_ne_zero j),ite_eq_left ⟨j,rfl⟩] at h
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  refine ⟨i,(mem_vectorFiber hk _ i).mp (by rw [hi];simp),fun y hy => ?_⟩
  have he := (mem_vectorFiber hk _ y).mpr hy
  rwa [hi,mem_singleton] at he

theorem vector_degree_iff (x : Fin 4 → ℤ) :
    x ∈ Set.range (M).p.degree ↔ x = 0 ∨ ∃ j, x = step j := by
  have h : x ∈ Set.range (M).p.degree ↔ (vectorFiber hk x).Nonempty :=
    exists_congr fun i => (mem_vectorFiber hk x i).symm
  rw [h,← card_pos,vector_count]
  split_ifs <;> simp_all

theorem vector_support (i : (M).Index) :
    (M).p.degree i = 0 ∨ ∃ j, (M).p.degree i = step j :=
  (vector_degree_iff hk _).mp ⟨i,rfl⟩

theorem vector_probe (a : Fin 4 → ℕ) :
    F₄.probeValue k (V).integrableModule a = 2 + ∑ j, y k a j := by
  let : Fintype (V).integrableModule.obj.Index := (V).alcoveFintype
  rw [F₄.probeValue_eq]
  refine (vector_sum hk (fun d => F₄.probePhase k a (F₄.dynkinCoordinates.symm d))).trans ?_
  have e := F₄.lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  have hz : F₄.probePhase k a 0 = 1 := map_one (weightExponential F₄.levelForm.form
    (F₄.shiftedLevel k) (F₄.shiftWeight a))
  rw [e,hz,one_add_one_eq_two,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine congrArg (2 + ·) (sum_congr rfl fun j _ => congrArg (letter k a j + ·) ?_)
  change F₄.probePhase k a (F₄.dynkinCoordinates.symm (-eps j)) = _
  have h : F₄.dynkinCoordinates.symm (-eps j) = -F₄.dynkinCoordinates.symm (eps j) :=
    eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
  rw [h]
  exact map_inv (weightExponential F₄.levelForm.form (F₄.shiftedLevel k)
    (F₄.shiftWeight a)) (Multiplicative.ofAdd (F₄.dynkinCoordinates.symm (eps j)))

end CatLib.WZW.TypeF
