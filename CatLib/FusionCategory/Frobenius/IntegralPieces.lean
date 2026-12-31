/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:41:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TamePieces
public import CatLib.FusionCategory.Frobenius.IndicatorPowers

/-! # Lifting characteristic functions on every configuration chart -/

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

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)}

omit [Algebra ℂ N] in
theorem same_integral {D E : Subring N} (u : D ≤ E) (v : E ≤ integralRing D) :
    integralRing E = integralRing D := by
  let _ := (Subring.inclusion u).toAlgebra
  have : IsScalarTower D E N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral D E := ⟨fun x =>
    RingHom.IsIntegralElem.of_map (f := Subring.inclusion u) E.subtype_injective (v x.2)⟩
  exact le_antisymm (fun x h => isIntegral_trans (R := D) (A := E) x h)
    fun _ m => (show IsIntegral D _ from m).tower_top

theorem piece_eq (p : 0 < m)
    (pow : ∀ j, y j ^ m ∈ baseRing (scalar V N) (weight a) i) :
    integralRing (piece V a i y) = integralRing (baseRing (scalar V N) (weight a) i) :=
  same_integral le_sup_left (sup_le base_int (poly_le
    (fun b => base_int (base_scalar _ _ _ b))
    fun j => IsIntegral.of_pow p (base_int (pow j))))

variable (T : Tame V W ρ z a m)
include T

namespace Tame

theorem fixed_var (j) : z j ∈ invariants ρ :=
  (T.gal.fixed _).mpr (IntermediateField.subset_adjoin _ _ (mem_range_self _))

theorem fixed (d) : (a d).val ∈ invariants ρ := by
  intro g
  rw [T.val]
  exact (form_map (ρ g).toRingHom z d).trans
    (congrArg (fun v => form v d) (funext fun j => T.fixed_var j g))

theorem base_fix (i : Choice (Form n)) :
    baseRing (scalar V N) (weight a) i ≤ invariants ρ :=
  generates a _ (fun c => T.gal.constants c.val) fun _ _ _ g => by
    rw [Units.val_div_eq_div_val,map_div₀,T.fixed _ g,T.fixed _ g]

variable [Finite G] [Infinite (ResidueField V)] {u : G → N} {v : N}

theorem lifting (cof : Cofinal W) (bin : Binary u) (q : Near ρ W u v 1)
    (i : Choice (Form n)) (r : N) (nr : r ≠ 0) :
    ∃ d ∈ integralRing (baseRing (scalar V N) (weight a) i), Near ρ W u d r := by
  obtain ⟨y,b,p,t⟩ := T.pieces i
  obtain ⟨d,h,e⟩ := t.lift_indicator T.pos T.gal.constants (fun j => T.base_fix i (p j))
    (q.indicator bin)
  rw [piece_eq T.pos p] at h
  exact Near.lift bin cof (q.move (by simpa only [map_one] using e)) h r nr

end Tame

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
