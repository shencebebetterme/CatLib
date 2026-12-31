/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:52:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumCoordinate

/-! # Removing the auxiliary loop from a surjective monodromy representation -/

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

variable (hn : 0 < n) {a : Intermediate H}

theorem split (γ : Path (slice H hn a) (slice H hn a)) :
    ∃ (p : Path a a) (d : Path unit unit),
      Fills (p.map (slice H hn).continuous) (d.map (vertical H hn a).continuous)
        (Path.refl (slice H hn a)) γ := by
  have left : adjust H (slice H hn a).val (mass H a) = a :=
    (adjust_twice hn _ _ _).trans (adjust_self a)
  have right : mass H (slice H hn a).val = unit.val := mass_adjust hn _ _
  let p : Path a a :=
    { toFun t := adjust H (γ t).val (mass H a)
      continuous_toFun := continuous_adjust.comp
        (γ.continuous.subtype_val.prodMk continuous_const)
      source' := by rw [γ.source,left]
      target' := by rw [γ.target,left] }
  let d : Path unit unit :=
    { toFun t := ⟨mass H (γ t).val,(γ t).2⟩
      continuous_toFun := ((mass H).continuous.comp γ.continuous.subtype_val).subtype_mk _
      source' := Subtype.ext (by rw [γ.source]; exact right)
      target' := Subtype.ext (by rw [γ.target]; exact right) }
  let F := fun s : I × I => setSum H hn (p s.1) (d (s.1 * s.2))
  have cont : Continuous F := continuous_setSum H hn
    (p.continuous.comp continuous_fst) (d.continuous.comp (continuous_fst.mul continuous_snd))
  refine ⟨p,d,⟨F,cont⟩,?_,?_,?_,?_⟩
  · intro t
    change setSum H hn (p t) (d (t * 0)) = _
    rw [mul_zero,d.source]
    rfl
  · intro t
    change setSum H hn (p 1) (d (1 * t)) = _
    rw [one_mul,p.target]
    rfl
  · intro t
    change setSum H hn (p 0) (d (0 * t)) = _
    rw [zero_mul,p.source,d.source]
    rfl
  intro t
  change setSum H hn (p t) (d (t * 1)) = _
  rw [mul_one]
  exact Subtype.ext ((adjust_twice hn (γ t).val _ _).trans (adjust_self _))

variable (T : Reading (Colored H) Q)

theorem slice_surj (sur : Surjective (read T (slice H hn a)))
    (kill : ∀ d : Path unit unit, walk T (d.map (vertical H hn a).continuous) = 1) :
    Surjective (read (T.pull (slice H hn)) a) := by
  intro g
  obtain ⟨γ,e⟩ := sur g
  obtain ⟨u,rfl⟩ := MulOpposite.op_surjective γ
  obtain ⟨l,eq⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  have r : FundamentalGroup.fromPath (.mk l) = u := CategoryTheory.End.ext eq
  rw [← r,read_loop] at e
  obtain ⟨p,d,C⟩ := split hn l
  refine ⟨MulOpposite.op (FundamentalGroup.fromPath (.mk p)),?_⟩
  have h := square T C
  rw [kill,mul_one,walk_refl,one_mul] at h
  exact h.trans e

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
