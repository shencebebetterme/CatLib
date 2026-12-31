/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:22:45 +08:00
-/
import integrations.gln.LineLocations

/-! # Marking the fibers of a tame cover of the affine line -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
variable {p n : ℕ} {B : Type} {b : B → K}

def centers (b : B → K) : Option B → K
  | some j => b j
  | none => 0

/-- The mark at infinity uses the untranslated coordinate. Repetitions
among the other centers are allowed, to pad to a fixed degree bound. -/
def tag (b : B → K) (w : HPlace K E) : Option (Option B) :=
  if h : ∃ i : Option B, loc w = i.map b then some h.choose else none

omit [FiniteDimensional (RatFunc K) E] in
theorem no_tag (w : HPlace K E) : tag b w = none ↔ ∀ i : Option B, loc w ≠ i.map b := by
  simp [tag]

omit [FiniteDimensional (RatFunc K) E] in
theorem tagged {i : Option B} (w : HPlace K E) (h : tag b w = some i) : loc w = i.map b := by
  unfold tag at h
  split at h
  · rename_i u
    obtain rfl := Option.some.inj h
    exact u.choose_spec
  contradiction

omit [FiniteDimensional (RatFunc K) E] in
theorem at_ordinary {w : HPlace K E} (h : tag b w = none) : loc w ≠ none :=
  no_tag w |>.mp h <| none

structure Bounds (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
    (p n : ℕ) (b : B → K) : Prop where
  small : Module.finrank (RatFunc K) E ≤ n
  tame : ∀ w : HPlace K E, ¬p ∣ ramIndex w
  ordinary : ∀ w : HPlace K E, tag b w = none → ramIndex w = 1

namespace Bounds
variable (H : Bounds K E p n b)

def marks : Marked E (HPlace K E) p n (coord K E) (centers b) where
  o := order
  tag := tag b
  nz := shift_ne_zero
  constant w c := (regular _ _ _).mpr (w.property.1 c)
  order w i hi := by
    have l := (ram w).2.1.trans H.small
    have e := tagged w hi
    cases i with
    | none => rw [order_infinite w e]; omega
    | some a => rw [centers,order_finite w e]; omega
  prime w i hi := by
    have e := tagged w hi
    cases i with
    | none => rw [order_infinite w e,dvd_neg,Int.natCast_dvd_natCast]; exact H.tame w
    | some a => rw [centers,order_finite w e,Int.natCast_dvd_natCast]; exact H.tame w
  good w hw := by
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (at_ordinary hw)
    exact ⟨a,by rw [order_finite w ha,H.ordinary w hw,Nat.cast_one]⟩
  regular w i hw := by
    rw [regular]
    exact w.val.sub_mem ((coord_regular w).mp (at_ordinary hw)) (w.property.1 _)
  lower w i := by
    by_cases e : loc w = none
    · have l := (ram w).2.1.trans H.small
      exact .inr (by rw [order_infinite w e]; omega)
    exact ((regular (curve K E) _ _).mpr
      (w.val.sub_mem ((coord_regular w).mp e) (w.property.1 _))).mono (by omega)

theorem pole_set [Finite B] :
    ∃ P : Finset (HPlace K E), (∀ w, w ∈ P ↔ H.marks.tag w ≠ none) ∧
      P.card ≤ Nat.card (Option B) * n := by
  let := Fintype.ofFinite B
  choose S m l _ using fun i : Option B => fiber (E := E) (i.map b)
  refine ⟨Finset.univ.biUnion S,fun w => ?_,?_⟩
  · change _ ↔ tag b w ≠ none
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,m,ne_eq,no_tag,not_forall,not_not]
  refine Finset.card_biUnion_le.trans ?_
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (l i).trans H.small

end Bounds

end CatLib.Frobenius.Gln.TameLine
