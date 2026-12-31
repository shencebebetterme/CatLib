/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:52:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkingInertia

/-! # Splitting off simultaneous translation -/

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
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

abbrev Punctured := {z : ℂ // z ≠ 0}

def unit : Punctured := ⟨1,one_ne_zero⟩

/-- Translate an ordered tuple to have the given sum. -/
def shift (a : Ordered n) (z : ℂ) : Ordered n :=
  ⟨fun j => a.val j + (z - ∑ i, a.val i) / n,fun _ _ e => a.2 (add_right_cancel e)⟩

theorem shift_diff (a : Ordered n) (z : ℂ) (i j) :
    (shift a z).val i - (shift a z).val j = a.val i - a.val j :=
  add_sub_add_right_eq_sub _ _ _

theorem shift_sum (hn : 0 < n) (a : Ordered n) (z : ℂ) :
    ∑ i, (shift a z).val i = z := by
  have ne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [shift,Finset.sum_add_distrib,nsmul_eq_mul,mul_div_cancel₀ _ ne]

theorem continuous_shift {X : Type} [TopologicalSpace X] {a : X → Ordered n} {z : X → ℂ}
    (h : Continuous a) (t : Continuous z) : Continuous (fun x => shift (a x) (z x)) :=
  (continuous_pi fun j => ((continuous_apply j).comp h.subtype_val).add
    ((t.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp h.subtype_val)).div_const _)).subtype_mk _

theorem shift_twice (hn : 0 < n) (a : Ordered n) (z w : ℂ) :
    shift (shift a z) w = shift a w := by
  apply Subtype.ext
  funext i
  change (shift a z).val i + (w - ∑ j, (shift a z).val j) / n = _
  rw [shift_sum hn]
  simp only [shift,add_assoc,← add_div]
  congr 2
  abel

def normalize (hn : 0 < n) (a : Ordered n) (z : Punctured) : Space n :=
  ⟨(shift a z.val).val,(shift a z.val).2,(shift_sum hn _ _).symm ▸ z.2⟩

theorem continuous_normalize (hn : 0 < n) {X : Type} [TopologicalSpace X]
    {a : X → Ordered n} {z : X → Punctured} (h : Continuous a) (t : Continuous z) :
    Continuous (fun x => normalize hn (a x) (z x)) :=
  (continuous_shift h t.subtype_val).subtype_val.subtype_mk _

open Intermediate

def adjust (H : Subgroup (Equiv.Perm (Fin n))) (a : Intermediate H) (z : ℂ) : Intermediate H :=
  Quotient.lift (fun t => mark H (shift t z)) (by
    rintro x _ ⟨s,rfl⟩
    apply (mark_eq H).mpr
    refine ⟨s,Subtype.ext (funext fun i => ?_)⟩
    simp only [shift,relabel,Function.comp_apply,Equiv.sum_comp]) a

theorem continuous_adjust : Continuous (fun u : Intermediate H × ℂ => adjust H u.1 u.2) :=
  ((openQuotient H).prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp
    ((continuous_mark H).comp (continuous_shift continuous_fst continuous_snd))

theorem adjust_twice (hn : 0 < n) (a : Intermediate H) (z w : ℂ) :
    adjust H (adjust H a z) w = adjust H a w := by
  obtain ⟨u,rfl⟩ := onto H a
  exact congrArg (mark H) (shift_twice hn u z w)

theorem adjust_self (a : Intermediate H) : adjust H a (mass H a) = a := by
  obtain ⟨u,rfl⟩ := onto H a
  apply congrArg (mark H)
  exact Subtype.ext (funext fun i => by simp [shift,mass_mark])

theorem mass_adjust (hn : 0 < n) (a : Intermediate H) (z) : mass H (adjust H a z) = z := by
  obtain ⟨u,rfl⟩ := onto H a
  exact shift_sum hn _ _

variable (H) (hn : 0 < n)

def setSum (a : Intermediate H) (z : Punctured) : Colored H :=
  ⟨adjust H a z.val,by rw [mass_adjust hn]; exact z.2⟩

theorem continuous_setSum {X : Type} [TopologicalSpace X] {a : X → Intermediate H}
    {z : X → Punctured} (h : Continuous a) (t : Continuous z) :
    Continuous (fun x => setSum H hn (a x) (z x)) :=
  (continuous_adjust.comp (h.prodMk t.subtype_val)).subtype_mk _

def slice : C(Intermediate H,Colored H) :=
  ⟨fun a => setSum H hn a unit,continuous_setSum H hn continuous_id continuous_const⟩

def vertical (a : Intermediate H) : C(Punctured,Colored H) :=
  ⟨setSum H hn a,continuous_setSum H hn continuous_const continuous_id⟩

theorem slice_mark (a : Ordered n) : slice H hn (mark H a) = forget H (normalize hn a unit) := rfl

theorem vertical_mark (a : Ordered n) (z) :
    vertical H hn (mark H a) z = forget H (normalize hn a z) := rfl

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
