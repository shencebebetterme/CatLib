/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:38:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDElementary
public import CatLib.Modular.WZW.TypeDFilter

/-! # The type D elementary symmetric polynomials in the column probe span

A signed subset has first orthogonal coordinate at most one, lies in
the integer coset, and satisfies both signed coordinate sum bounds.
Dominant weights with those bounds are columns in the same size range.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open Finset DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn
local notation "J" => Bool × Fin n
local notation "K" => column hn hk

theorem region_subset (s : Finset (J)) :
    Region s.card ((T).dynkinCoordinates (subsetWeight hn s)) := by
  let z : Fin n := ⟨0,by omega⟩
  rw [subsetWeight_coords]
  unfold Region
  refine ⟨?_,?_,fun u => ?_⟩
  · rw [map_sum]
    calc
      _ ≤ ∑ j ∈ s, if j = (true,z) then (2 : ℤ) else 0 := by
        refine sum_le_sum fun j _ => ?_
        rcases j with ⟨_ | _,i⟩ <;> simp [step,first_eps hn,z,Fin.ext_iff]
        split_ifs <;> omega
      _ ≤ 2 := by rw [sum_ite_eq']; split <;> omega
  · rw [map_sum,Int.cast_sum]
    refine sum_eq_zero fun j _ => ?_
    rcases j with ⟨_ | _,i⟩ <;> simp only [step, Bool.false_eq_true,ite_false,ite_true,
      map_neg, first_eps hn] <;> split <;> decide
  · rw [map_sum]
    calc
      _ ≤ ∑ _ ∈ s, (2 : ℤ) := by
        refine sum_le_sum fun j _ => ?_
        rcases j with ⟨_ | _,i⟩ <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,
          map_neg,boxes_eps hn] <;> split <;> omega
      _ = _ := by simp [mul_comm]

theorem level_of_region (a : Fin n → ℕ) {r : ℕ} (h : Region r (fun i => (a i : ℤ))) :
    (T).level a ≤ 2 := by
  have he : (T).signedLevel (fun i => (a i : ℤ)) ≤ 2 := by
    apply le_trans _ h.1
    change (∑ i, (a i : ℤ) * ((T).comark i : ℤ)) ≤ ∑ i, firstEntry i * (a i : ℤ)
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    simp only [comark, firstEntry,rank]
    split_ifs <;> omega
  rw [(T).signedLevel_cast] at he
  exact_mod_cast he

abbrev exteriorSpan (r : ℕ) : Submodule ℂ ((Fin n → ℕ) → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : Fin (r+1) × Bool =>
    (T).probeValue k ((K) j.1.val j.2).integrableModule))

theorem subsetOrbit_mem (r : ℕ) (s : Finset (J)) (hs : s.card = r) :
    (T).orbitProbe k (subsetWeight hn s) ∈ exteriorSpan hn hk r := by
  obtain ⟨w,hd,-⟩ := (T).dominant_representative (subsetWeight hn s)
  obtain ⟨p,hp⟩ := subsetWeight_orbit hn w
  rw [← (T).orbitProbe_onLattice k w, hp]
  rw [hp] at hd
  let x := subsetWeight hn (s.map p.toEmbedding)
  let d := (T).dynkinCoordinates x
  let a := fun i => (d i).toNat
  have h := region_subset hn (s.map p.toEmbedding)
  rw [card_map,hs] at h
  change Region r d at h
  have ha : (fun i => (a i : ℤ)) = d := funext fun i => Int.toNat_of_nonneg (hd i)
  rw [← ha] at h
  let z : Weight (T) k := ⟨a,(level_of_region hn a h).trans hk⟩
  have hz : z.vector = x := (congrArg (T).dynkinCoordinates.symm ha).trans
    ((T).dynkinCoordinates.symm_apply_apply _)
  rw [show subsetWeight hn (s.map p.toEmbedding) = z.vector from hz.symm]
  refine (T).orbitProbe_mem_of_closed k (exteriorSpan hn hk r) (fun b => Region r b.degree) ?_ ?_ z h
  · intro b hb
    obtain ⟨m,_,hm,u,rfl⟩ := region_column hn hk r b hb
    exact Submodule.subset_span ⟨(⟨m,Nat.lt_succ_of_le hm⟩,u),rfl⟩
  · intro b hb c i e _
    rw [← e]
    exact region_basis hn b hb i

theorem elementary_mem (r : ℕ) (_hr : r ≤ n) :
    (fun b => elementary hn k b r) ∈ Submodule.span ℂ (Set.range (fun j : Fin (r+1) × Bool =>
      (T).probeValue k ((K) j.1.val j.2).integrableModule)) :=
  (signedLetters hn).elementary_mem k (exteriorSpan hn hk r) r (subsetOrbit_mem hn hk r)

end CatLib.WZW.TypeD
