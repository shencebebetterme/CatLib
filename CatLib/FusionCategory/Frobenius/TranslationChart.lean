/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:46:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VanishingForms

/-! # The chart where only the translation coordinate vanishes -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

def onlySum (n : ℕ) : Set (Form n) := {some none}

def diff (a : Edge n) : Form n := some (some a)

def pair (a : Edge n) : Set (Form n) := {none,diff a}

/-- Take the sum first. On pairs with the constant, select the
difference. On triples with its opposite, select the constant. -/
def translationChart (n : ℕ) : Choice (Form n) := fun s =>
  if h : some none ∈ s.val then ⟨some none,h⟩
  else if h : ∃ a, s.val = pair a then ⟨diff h.choose,(congrArg (fun U => diff h.choose ∈ U) h.choose_spec).mpr (by simp [pair])⟩
  else if h : none ∈ s.val then ⟨none,h⟩
  else anyChoice _ s

theorem translation_priority (n) : Priority (onlySum n) (translationChart n) := by
  rintro s b m (rfl : b = some none)
  simp [translationChart,m,onlySum]

def opposite (a : Edge n) : Edge n := ⟨(a.val.2,a.val.1),a.2.symm⟩

theorem triple_ne (a : Edge n) : ¬∃ b, insert (diff (opposite a)) (pair a) = pair b := by
  rintro ⟨b,e⟩
  have t : diff a ∈ pair b := e ▸ (by simp [pair])
  have w : diff (opposite a) ∈ pair b := e ▸ (by simp)
  simp only [pair,diff,Set.mem_insert_iff,Set.mem_singleton_iff,
    reduceCtorEq,Option.some.injEq,false_or] at t w
  exact a.2 ((congrArg (fun e : Edge n => e.val.1) (t.trans w.symm)))

theorem choice_pair (a : Edge n) :
    (translationChart n ⟨pair a,by simp [pair]⟩).val = diff a := by
  have h : ∃ b, pair a = pair b := ⟨a,rfl⟩
  have t : diff a ∈ pair h.choose := h.choose_spec ▸ (by simp [pair])
  have e : diff h.choose = diff a :=
    ((Set.mem_insert_iff.mp t).resolve_left (by simp [diff])).symm
  have ne : some none ∉ pair a := by simp [pair,diff]
  simp only [translationChart,ne,dite_false,h,dite_true,e]

theorem choice_triple (a : Edge n) :
    (translationChart n ⟨insert (diff (opposite a)) (pair a),by simp⟩).val = none := by
  have ne : some none ∉ insert (diff (opposite a)) (pair a) := by simp [pair,diff]
  have t : none ∈ insert (diff (opposite a)) (pair a) := by simp [pair]
  simp only [translationChart,ne,dite_false,triple_ne,t,dite_true]

structure Interior (k : Type) [Field k] [Algebra k K] (x : Fin n → K) (D : Subring K) : Prop where
  constants : ∀ b, algebraMap k K b ∈ D
  coords : ∀ i, x i ∈ D
  inverse : ∀ i j, i ≠ j → (x i - x j)⁻¹ ∈ D

theorem interior (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    Interior k x (ring k (weight (units h hn)) (translationChart n)) := by
  let a := units h hn
  let D := ring k (weight a) (translationChart n)
  have reg : regular a (translationChart n) D := by
    unfold D ring
    rw [affine_eq]
    exact chart _ _ _
  have sc (b) : algebraMap k K b ∈ D := (affine k _ _).algebraMap_mem _
  have one : (a none).val = 1 := rfl
  have d (i j) : x i - x j ∈ D := by
    by_cases e : i = j
    · rw [e,sub_self]; exact D.zero_mem
    let b : Edge n := ⟨(i,j),e⟩
    have z := reg ⟨pair b,by simp [pair]⟩ none (by simp [pair])
    rw [choice_pair,Units.val_div_eq_div_val,one,div_one] at z
    exact z
  refine ⟨sc,fun i => ?_,fun i j e => ?_⟩
  · have sum : (∑ j, x j) ∈ D := by
      let s : Block (Form n) := ⟨{some none,none},by simp⟩
      have z := reg s none (by simp [s])
      have t := translation_priority n s (some none) (by simp [s]) rfl
      rw [show (translationChart n s).val = some none from t,Units.val_div_eq_div_val,one,div_one] at z
      exact z
    have m : algebraMap k K (n:k) * x i ∈ D := by
      rw [map_natCast,recover]
      exact D.add_mem sum (D.sum_mem fun j _ => d i j)
    have z := D.mul_mem (sc (n:k)⁻¹) m
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at z
  let b : Edge n := ⟨(i,j),e⟩
  have z := reg ⟨insert (diff (opposite b)) (pair b),by simp⟩ (diff b) (by simp [pair])
  rw [choice_triple,Units.val_div_eq_div_val,one,one_div] at z
  exact z

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
