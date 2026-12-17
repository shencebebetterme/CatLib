/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:46:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBOrbit

/-! # Sign subsets for the spin orbit of type B

A subset records which orthogonal coordinates have negative sign.
Adjacent reflections swap membership and the short-root reflection
toggles the final index. The empty subset is the only dominant weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType QuantumGroup.Lusztig WeightModule Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "U" => spinNode hn
local notation "L" => Fin n → ℤ

def spinDegree (s : Finset (Fin n)) : L := Pi.single (U) 1 - ∑ j ∈ s, eps j

theorem spinDegree_empty : spinDegree hn ∅ = (spin hn hk).degree := by
  ext i
  change spinDegree hn ∅ i = (((Pi.single (U) 1 : Fin n → ℕ) i : ℤ))
  simp [spinDegree,Pi.single_apply]

private theorem degree_step (s : Finset (Fin n)) (i j : Fin n) (e : i.val+1 = j.val) :
    spinDegree hn s i = (if j ∈ s then 1 else 0) - (if i ∈ s then 1 else 0) := by
  have ne : i ≠ (U) := by simp [spinNode,Fin.ext_iff]; omega
  have he (l : Fin n) : l.val = i.val+1 ↔ l = j := by rw [e,Fin.ext_iff]
  simp [spinDegree,ne,Finset.sum_apply,eps,he,
    show i.val+1 ≠ n by omega,sum_sub_distrib]

private theorem degree_last (s : Finset (Fin n)) :
    spinDegree hn s (U) = 1 - (if (U) ∈ s then 2 else 0) := by
  have e : (U).val+1 = n := by simp [spinNode]; omega
  simp [spinDegree,Finset.sum_apply,eps,e,fun j : Fin n => j.isLt.ne]

theorem spin_twice : (spin hn hk).degree + (spin hn hk).degree = ∑ j : Fin n, eps j := by
  rw [← spinDegree_empty hn hk]
  suffices spinDegree hn univ = -spinDegree hn ∅ by
    simp only [spinDegree,sum_empty,sub_zero] at this ⊢
    rw [sub_eq_iff_eq_add] at this
    apply add_left_cancel (a := -(Pi.single (U) 1 : Fin n → ℤ))
    rw [← this]
    abel
  ext i
  rw [Pi.neg_apply]
  by_cases h : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,h⟩
    simp [degree_step hn _ i j rfl]
  · have hi : i = (U) := Fin.ext (by simp [spinNode]; omega)
    rw [hi,degree_last,degree_last]
    simp

theorem spinDegree_injective : Function.Injective (spinDegree hn) := by
  intro s t h
  ext i
  suffices ∀ m : ℕ, ∀ j : Fin n, n ≤ j.val+m → (j ∈ s ↔ j ∈ t) from this n i (by omega)
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have he := congrFun h j
    by_cases e : j.val+1 < n
    · let l : Fin n := ⟨j.val+1,e⟩
      have hl := ih l (by dsimp [l]; omega)
      rw [degree_step hn _ j l rfl,degree_step hn _ j l rfl] at he
      grind
    have hj : j = (U) := Fin.ext (by simp [spinNode]; omega)
    rw [hj, degree_last, degree_last] at he
    rw [hj]
    split_ifs at he <;> simp_all

private theorem insert_degree (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    spinDegree hn (insert i s) = spinDegree hn s - eps i := by
  rw [spinDegree,spinDegree,sum_insert hi]
  abel

private theorem erase_degree (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    spinDegree hn (s.erase i) = spinDegree hn s + eps i := by
  have e := insert_degree hn (s.erase i) i (notMem_erase _ _)
  rw [insert_erase hi] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

theorem reflect_spinDegree (i : Fin n) (s : Finset (Fin n)) :
    ∃ u, reflectedDegree ((T).quantumDatum 0) i (spinDegree hn s) = spinDegree hn u := by
  change ∃ u, spinDegree hn s - spinDegree hn s i • (T).cartan i = spinDegree hn u
  by_cases e : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,e⟩
    rw [degree_step hn s i j rfl]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact ⟨s,by simp [hi,hj]⟩
    · refine ⟨insert j (s.erase i), ?_⟩
      rw [insert_degree hn _ _ (fun h => hj (mem_of_mem_erase h)),erase_degree hn s i hi]
      simp only [hi,hj,ite_true,ite_false,zero_sub,neg_one_smul,← eps_step hn i j rfl]
      abel
    · refine ⟨insert i (s.erase j), ?_⟩
      rw [insert_degree hn _ _ (fun h => hi (mem_of_mem_erase h)),erase_degree hn s j hj]
      simp only [hi,hj,ite_true,ite_false,sub_zero,one_smul,← eps_step hn i j rfl]
      abel
    · exact ⟨s,by simp [hi,hj]⟩
  have he : i = (U) := Fin.ext (by simp [spinNode]; omega)
  rw [he, degree_last, ← eps_last hn (U) (by simp [spinNode]; omega)]
  by_cases h : (U) ∈ s
  · exact ⟨s.erase (U),by rw [erase_degree hn _ _ h]; norm_num [h]⟩
  · exact ⟨insert (U) s,by rw [insert_degree hn _ _ h]; simp [h]⟩

private theorem spin_dominant (s : Finset (Fin n)) (h : ∀ i, 0 ≤ spinDegree hn s i) :
    s = ∅ := by
  by_contra e
  let i := s.max' (nonempty_iff_ne_empty.mpr e)
  have hi : i ∈ s := max'_mem _ _
  have he := h i
  by_cases l : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,l⟩
    have hj : j ∉ s := fun t => (not_le_of_gt (show i < j from Nat.lt_succ_self _) (le_max' _ _ t))
    rw [degree_step hn s i j rfl] at he
    simp [hi,hj] at he
  have hu : i = (U) := Fin.ext (by simp [spinNode]; omega)
  rw [hu,degree_last] at he
  simp [← hu,hi] at he

theorem spin_mem (s : Finset (Fin n)) :
    (T).dynkinCoordinates.symm (spinDegree hn s) ∈ Set.range (spin hn hk).translate := by
  obtain ⟨w,hw,_⟩ := (T).dominant_representative ((T).dynkinCoordinates.symm (spinDegree hn s))
  obtain ⟨u,he⟩ := (T).onLattice_family _ (reflect_spinDegree hn) w s
  rw [he, Equiv.apply_symm_apply] at hw
  rw [spin_dominant hn u hw,spinDegree_empty hn hk] at he
  refine ⟨w⁻¹, ?_⟩
  change (T).onLattice w⁻¹ ((T).dynkinCoordinates.symm (spin hn hk).degree) = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

def spinEquiv : Finset (Fin n) ≃ (spin hn hk).Orbit :=
  Equiv.ofBijective (fun s => ⟨_,spin_mem hn hk s⟩) (by
    constructor
    · intro i j e
      exact spinDegree_injective hn ((T).dynkinCoordinates.symm.injective (congrArg Subtype.val e))
    · rintro ⟨_,w,rfl⟩
      obtain ⟨s,he⟩ := (T).onLattice_family _ (reflect_spinDegree hn) w ∅
      rw [spinDegree_empty hn hk] at he
      exact ⟨s,Subtype.ext he.symm⟩)

end CatLib.WZW.TypeB
