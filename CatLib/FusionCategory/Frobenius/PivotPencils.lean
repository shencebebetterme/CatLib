/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:47:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DisjointTurns
public import CatLib.FusionCategory.Frobenius.PivotRatios

/-! # Pencils transverse to a single chart coordinate -/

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

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {X Q : Type} [TopologicalSpace X] [Group Q]

variable {a : Ordered n} {c : Fin n → ℂ} {m : ℕ} {T : Reading (Ordered n) Q}

open Filter Shrinking
variable {b : Fin (n+1) → Form n} {i : Fin n} {d : Space n}

def cutoff (i : Fin n) (j : Fin (n+1)) (t : ℂ) := if j ≤ i.castSucc then t else 1

structure Pencil (b : Fin (n+1) → Form n) (i : Fin n) (d : Space n) where
  basis : Spanning b
  center : Option (Fin n) → ℂ
  offset : Option (Fin n) → ℂ
  sum : center + offset = longer d.val
  axis : ∀ t j, homogeneous (center + t • offset) (b j) = cutoff i j t * form d.val (b j)

theorem pencil (s : Spanning b) (i : Fin n) (d : Space n) : Nonempty (Pencil b i d) := by
  have pos : 0 < n := by
    by_contra! z
    exact d.2.2 (Finset.sum_eq_zero fun j _ => (not_lt.mpr (z.trans (Nat.zero_le _)) j.isLt).elim)
  let u := chartMap ℂ b
  obtain ⟨v,h⟩ := (s.bijective (Nat.cast_ne_zero.mpr pos.ne' : (n:ℂ) ≠ 0)).2
    (fun j => cutoff i j 0 * form d.val (b j))
  refine ⟨s,v,longer d.val - v,add_sub_cancel _ _,fun t j => ?_⟩
  change u (v + t • (longer d.val - v)) j = _
  rw [map_add,map_smul,map_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    show u v _ = _ from congrFun h j,show u (longer d.val) j = _ from homogeneous_longer _ _]
  by_cases e : j ≤ i.castSucc <;> simp [cutoff,e]

theorem nonzero (d : Space n) (a : Form n) : form d.val a ≠ 0 := by
  rcases a with _|(_|e)
  · exact one_ne_zero
  · exact d.2.2
  exact sub_ne_zero.mpr (d.2.1.ne e.2)

namespace Pencil
variable (P : Pencil b i d)

def atScale (t : ℂ) : Option (Fin n) → ℂ := P.center + t • P.offset

theorem atScale_eq (t j) : P.atScale t j = P.center j + t * P.offset j := rfl

theorem special (t : ℂ) (nt : t ≠ 0) {a : Form n} (m : a ∈ range b) :
    homogeneous (P.atScale t) a ≠ 0 := by
  obtain ⟨j,rfl⟩ := m
  rw [atScale,P.axis]
  exact mul_ne_zero (by unfold cutoff; split <;> simp [nt]) (nonzero _ _)

theorem denominator (t : ℂ) (nt : t ≠ 0) : P.atScale t none ≠ 0 :=
  P.special t nt P.basis.one

theorem kind : (∀ t, P.atScale t none = t) ∨ (∀ t, P.atScale t none = 1) := by
  obtain ⟨j,h⟩ := P.basis.one
  have e (t) := P.axis t j
  simp only [h,homogeneous,form,mul_one] at e
  by_cases q : j ≤ i.castSucc
  · exact Or.inl fun t => (e t).trans (ite_eq_left q)
  exact Or.inr fun t => (e t).trans (ite_eq_right q)

theorem ratio (t : ℂ) (nt : t ≠ 0) (j : Fin n) :
    ratios b (normalized (P.atScale t)) j =
      ratios b d.val j * (if j = i then t else 1) := by
  simp only [ratios,normalized_form _ (P.denominator _ nt),
    div_div_div_cancel_right₀ (P.denominator _ nt)]
  rw [atScale,P.axis,P.axis]
  rcases lt_trichotomy j i with e|e|e
  · have a : j.castSucc ≤ i.castSucc := e.le
    have c : j.succ ≤ i.castSucc := (show j.val + 1 ≤ i.val from e)
    simp [cutoff,a,c,e.ne,mul_div_mul_left _ _ nt]
  · subst j
    simp [cutoff,mul_comm]
    rw [mul_div_assoc]
  have a : ¬j.castSucc ≤ i.castSucc := e.not_ge
  have c : ¬j.succ ≤ i.castSucc := fun z => e.not_ge (Nat.le_of_succ_le z)
  simp [cutoff,a,c,e.ne']

end Pencil

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
