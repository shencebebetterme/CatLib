/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:01:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartRatios
public import CatLib.FusionCategory.Frobenius.OpenActions

/-! # Lifting charts after adjoining tame roots of all forms -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {E R B k K : Type} [CommRing R] [CommRing B] [Field k] [Field K] [Algebra k K]
    {x : E → K} {a y : E → Rˣ} {i : Choice E} {n p m : ℕ} {e : B →+* R}
    {r : R →+* K} {U : Subring K}

theorem ratio_power (root : ∀ d, y d ^ m = a d) (b c : E) :
    (y b / y c).val ^ m = (a b / a c).val := by
  rw [← Units.val_pow_eq_pow_val,div_pow,root,root]

theorem residue_inv (r : R →+* K) (u : Rˣ) : r (u⁻¹).val = (r u.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])

namespace Flag

variable (f : Flag k x i n)
    [Fintype E] (compat : Compatible k x e a) (root : ∀ d, y d ^ m = a d)
    (L : Levels p r U) (reg : regular a i (U.comap r))
    (sc : ∀ b, e b ∈ L.regular) (co : ∀ j, (f.coord y j).val ∈ L.regular)

include compat root reg sc co in
theorem lift_base [IsDomain R] [CharZero R] [Fact p.Prime] [CharP K p] :
    baseRing e (weight a) i ≤ L.regular := by
  refine f.generates compat sc ?_ reg ?_
  · intro j
    rw [coord,← ratio_power root]
    exact L.regular.pow_mem (co j) _
  intro u h w
  apply L.invert h
  rw [← residue_inv]
  exact w

variable [IsDomain R] [CharZero R] [Fact p.Prime] [CharP K p]
    (t : (m:K) ≠ 0)
    (unroot : ∀ b c, r (a b / a c).val ∈ U → r (y b / y c).val ∈ U)

include compat root reg sc co t unroot

theorem lift_units (d : E) :
    (f.unit y d).val ∈ L.regular ∧ ((f.unit y d)⁻¹).val ∈ L.regular := by
  have h := f.lift_base compat root L reg sc co
  have u := f.units compat (base_scalar e (weight a) i) (f.coords (chart a e i)) d
  have w := L.reduce (L.all_iff.mp (h u) 1)
  have v : (r (f.unit y d).val)⁻¹ ∈ U := by
    rw [← residue_inv,unit,inv_div]
    apply unroot
    have z := f.unit_inv reg d
    rw [unit,inv_div] at z
    exact z
  have l := L.unit_root t (unroot _ _ w) v ((f.unit y d).isUnit.map r).ne_zero
    (by rw [ratio_power root]; exact h u)
  exact ⟨l,L.invert l v⟩

theorem lift_fraction (b c : E) (bc : f.tier b ≤ f.tier c) :
    (y b / y c).val ∈ L.regular := by
  have z := f.lift_units compat root L reg sc co t unroot
  have l := L.regular.mul_mem (L.regular.mul_mem (z b).1 (f.chain co _ _ bc)) (z c).2
  rwa [← Units.val_mul,← Units.val_mul,unit,unit,inv_div,div_mul_div_cancel,div_mul_div_cancel] at l

theorem lift_compare (b c : E) :
    (y b / y c).val ∈ L.regular ∨ ((y b / y c)⁻¹).val ∈ L.regular := by
  rw [inv_div]
  exact (le_total (f.tier b) (f.tier c)).imp (f.lift_fraction compat root L reg sc co t unroot _ _)
    (f.lift_fraction compat root L reg sc co t unroot _ _)

end Flag

variable [Fintype E] (f : ∀ i, Flag k x i n)

def axes (y : E → Rˣ) (i : Choice E) (j : Fin n) : Rˣ := (f i).coord y j

theorem opens (e : B →+* R) (root : ∀ d, y d ^ m = a d) :
    OpenRoots m e (weight a) (axes f y) where
  direct i j := by
    rw [axes,Flag.coord,ratio_power root]
    exact (f i).coords (chart a e i) j
  inverse i j := by
    rw [axes,Flag.coord,inv_div,ratio_power root]
    exact every _ _ _ _

variable [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    {D : Choice E → Subring K} {V : Choice E → Choice E → Subring K}

theorem frames (compat : Compatible k x e a) (red : Reduction p r)
    (root : ∀ d, y d ^ m = a d) (t : (m:K) ≠ 0)
    (reg : ∀ i, regular a i ((D i).comap r))
    (unroot : ∀ i b c, r (a b / a c).val ∈ D i → r (y b / y c).val ∈ D i)
    (sc : ∀ i b, r (e b) ∈ D i) (split : ∀ b, ∃ a c, b = a^p + (p:B)*c)
    (localCoord : ∀ i, Coordinates p (r ∘ values (axes f y i)) (D i))
    (crossCoord : ∀ i j, Coordinates p (r ∘ values (axes f y i)) (V i j))
    (left : ∀ i j, D i ≤ V i j) (right : ∀ i j, D j ≤ V i j) :
    Frames p r (weight a) D V (axes f y) where
  red := red
  chart := localCoord
  cross := crossCoord
  left := left
  right := right
  ratio i j :=
    (f i).lift_base compat root (levels red (localCoord i)) (reg i)
      ((levels red (localCoord i)).constants e (sc i) split)
      (lifted red (localCoord i)) (base_ratio e _ i j)
  compare i j l :=
    (f i).lift_compare compat root (levels red (localCoord i)) (reg i)
      ((levels red (localCoord i)).constants e (sc i) split)
      (lifted red (localCoord i)) t (unroot i) ((f j).pivot l.castSucc) ((f j).pivot l.succ)

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
