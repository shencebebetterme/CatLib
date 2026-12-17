/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:42:45 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterReciprocity
public import CatLib.Modular.WZW.CharacterEvaluation

/-! # Recovering a character from a triangular expansion and separating probes

Label a sequence of weights by 0 through n. The unknown character is a
leading character plus a combination of an initial segment. Reciprocity
with the known probes gives the relations that eliminate this segment.
The leading weight may be replaced by one with identical probe values.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {t : DynkinType} {k n r d l : ℕ}
local notation "J" => Fin (n+1)

theorem character_of_column (E : ℕ → Weight t k) (a : Weight t k) (hr : r ≤ n) (hd : d ≤ r)
    (hl : 0 < d → d+1 ≤ l)
    (lower : ∃ c : Fin d → ℂ, ∀ b : Weight t k, a.actualCharacter b =
      t.character k a.val b + ∑ i, c i * t.character k (E i.val).val b)
    (p : ℕ → (Fin t.rank → ℕ) → ℂ)
    (known : ∀ m < l, p m ∈ t.probeSpace k)
    (same : ∀ m < l, p m (E r).val = p m a.val)
    (indep : ∀ (R : Finset J), R.card ≤ l → 0 ∈ R → ∀ g : J → ℂ,
      (∀ m < l, ∑ j ∈ R, g j * p m (E j.val).val = 0) → ∀ j ∈ R, g j = 0) :
    a.HasAlcoveCharacter := by
  obtain ⟨c,he⟩ := lower
  apply Weight.hasAlcoveCharacter_of_actualCharacter
  intro b
  rw [he]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  let h := t.longestAction k
  let top : J := ⟨r,by omega⟩
  let inc : Fin d ↪ J := ⟨fun j => ⟨j.val, by omega⟩,
    fun _ _ e => Fin.ext (congrArg (fun s : J => s.val) e)⟩
  let R := insert top (univ.map inc)
  have hn' : top ∉ univ.map inc := by
    intro hx
    obtain ⟨j,_,hj⟩ := mem_map.mp hx
    have e : j.val = r := congrArg Fin.val hj
    omega
  have hR : R.card ≤ l := by
    rw [card_insert_of_notMem hn', card_map, card_univ, Fintype.card_fin]
    exact hl (Nat.zero_lt_of_lt i.isLt)
  let g (s : J) := if hs : s.val < d then c ⟨s.val,hs⟩ * ((E s.val).qdim : ℂ)
    else (a.qdim : ℂ) - h.dimension a
  have gi (j : Fin d) : g (inc j) = c j * ((E j.val).qdim : ℂ) := by
    dsimp only [g,inc,Function.Embedding.coeFn_mk]
    rw [dite_eq_left j.isLt]
  have gt : g top = (a.qdim : ℂ) - h.dimension a := by
    unfold g
    rw [dite_eq_right (show ¬ top.val < d by exact Nat.not_lt.mpr hd)]
  have test (m : ℕ) (hm : m < l) : ∑ j ∈ R, g j * p m (E j.val).val = 0 := by
    rw [sum_insert hn', sum_map, gt, show top.val = r from rfl, same m hm]
    simp_rw [gi]
    exact character_reciprocity h a (fun j : Fin d => E j.val) c he (known m hm)
  have h0 : 0 ∈ R := mem_insert_of_mem (mem_map.mpr
    ⟨⟨0, Nat.zero_lt_of_lt i.isLt⟩, mem_univ _, Fin.ext rfl⟩)
  have hi := indep R hR h0 g test (inc i) (mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  rw [gi] at hi
  have ci := (mul_eq_zero.mp hi).resolve_right (Complex.ofReal_ne_zero.mpr (E i.val).qdim_pos.ne')
  rw [ci, zero_mul]

end CatLib.WZW.DynkinType
