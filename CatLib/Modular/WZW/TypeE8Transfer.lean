/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:16:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Layer
public import CatLib.Modular.WZW.TypeE8Upward
public import CatLib.Modular.WZW.TypeE8DiagonalLower
public import CatLib.Modular.WZW.TypeE8Square

/-! # Using solved rows to lift adjoint edges and diagonal maps -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

open Finset

namespace Before
variable {a : Weight E₈ k} (b : Before hk a)

include b in
theorem transfer (r : Row hk a) (x : W) (i : Fin 120)
    (he : x.degree = a.degree + eps i) (hn : i ∉ newIndices a)
    (u v : Fin 8 → ℕ) (hu : u ≤ a.val) (hl : E₈.level u < E₈.level a.val)
    (hv : E₈.level v ≤ E₈.level a.val)
    (hs : (fun j => (v j : ℤ)) = (fun j => (u j : ℤ)) + eps i) :
    r.diff x = 0 := by
  let c : L := ⟨u,hl.le.trans a.property⟩
  let d : L := ⟨v,hv.trans a.property⟩
  obtain ⟨p⟩ := row_nonempty hk c
  have h := p.edge_retract d (true,i) hs ((b.lower c hl).2 p _)
  obtain ⟨w,hw⟩ := upward_occurs hk a c d x i hu hs he h
  exact r.edge_zero (b.accurate hk) x (b.known hk x i he hn) (true,i) he (r.label_of_highest x hw)

include b in
theorem single_map (c : L) (h : E₈.level c.val < E₈.level a.val)
    (i : Fin 8) (e : c.val = Pi.single i 1) :
    ∃ f : c.integrableModule ⟶ c.integrableModule ⊗ (V).integrableModule, f ≠ 0 := by
  have hl := h.trans_le a.property
  obtain ⟨hc,sc⟩ := b.lower c h
  obtain ⟨p⟩ := row_nonempty hk c
  have hd := sc p (closedLabel c)
  rw [p.diagonal_eq hc hl] at hd
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
    (Complex.ofReal_ne_zero.mpr c.qdim_pos.ne'))).resolve_left
      (Complex.ofReal_ne_zero.mpr c.qdim_pos.ne'))
  have hs : (univ.filter fun j => c.val j ≠ 0) = {i} := by
    ext j
    simp [e,Pi.single_apply]
  rw [hs,card_singleton] at hz
  have he : Module.finrank ℂ
      (c.integrableModule ⟶ c.integrableModule ⊗ (V).integrableModule) = 1 := by exact_mod_cast hz
  exact Module.finrank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_eq Nat.zero_lt_one he.symm)

include b in
theorem diagonal_pair (r : Row hk a) (hl : E₈.level a.val < k) (i j : Fin 8)
    (ne : i ≠ j) (hi : 0 < a.val i) (hj : 0 < a.val j)
    (hs : ∀ u, u ≠ i → u ≠ j → a.val u = 0)
    (li : E₈.level (Pi.single i 1) < E₈.level a.val)
    (lj : E₈.level (Pi.single j 1) < E₈.level a.val) : r.diff (closedLabel a) = 0 := by
  let c : L := ⟨Pi.single i 1,li.le.trans a.property⟩
  let d : L := ⟨Pi.single j 1,lj.le.trans a.property⟩
  obtain ⟨f,hf⟩ := b.single_map hk c li i rfl
  obtain ⟨g,hg⟩ := b.single_map hk d lj j rfl
  have le (q : Fin 8) (hq : 0 < a.val q) : Pi.single q 1 ≤ a.val := by
    intro u
    rw [Pi.single_apply]
    split
    · subst u
      exact hq
    exact Nat.zero_le _
  have lo := diagonal_lower hk a c d (le i hi) (le j hj) i j ne
    (fun u hu => Pi.single_eq_of_ne hu _) (fun u hu => Pi.single_eq_of_ne hu _) f g hf hg
  have up := diagonal_bound hk a
  have hc : (univ.filter fun u => a.val u ≠ 0).card = 2 := by
    have e : (univ.filter fun u => a.val u ≠ 0) = {i,j} := by
      ext u
      by_cases h : u = i
      · simp [h,hi.ne']
      by_cases h' : u = j
      · simp [h',hj.ne']
      simp [hs u h h',h,h']
    rw [e,card_pair ne]
  have he := le_antisymm up (hc.symm ▸ lo)
  rw [r.diagonal_eq (b.accurate hk) hl,he,sub_self,mul_zero,zero_mul]

include b in
theorem diagonal_adjoint (r : Row hk a) (hl : E₈.level a.val < k)
    (ha : a.val = ![0,0,0,0,0,0,0,1]) : r.diff (closedLabel a) = 0 := by
  have hv : a = V := by
    apply Subtype.ext
    rw [ha,show (V).val = E₈.adjointLabel from rfl,adjointLabel_E₈]
    decide +kernel
  subst a
  have hk' : 3 ≤ k := by rw [adjoint_level hk] at hl;omega
  obtain ⟨p⟩ := adjoint_retract hk'
  have : Simple (V).integrableModule := (V).simple_integrableModule
  have lo : 1 ≤ Module.finrank ℂ
      ((V).integrableModule ⟶ (V).integrableModule ⊗ (V).integrableModule) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨p.i,fun h => id_nonzero _ (by rw [← p.retract,h,Limits.zero_comp])⟩
  have hc : (univ.filter fun u => (V).val u ≠ 0).card = 1 := by rw [ha];decide
  have he := le_antisymm (diagonal_bound hk (V)) (hc.symm ▸ lo)
  rw [r.diagonal_eq (b.accurate hk) hl,he,sub_self,mul_zero,zero_mul]

end Before

end CatLib.WZW.TypeE8
