/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:55:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DistinctReduction

/-! # Triviality of the auxiliary translation monodromy -/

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

open Shrinking Filter

variable (hn : 0 < n) (a : Ordered n)

def translation (d : Path unit unit) :
    Path (normalize hn a unit) (normalize hn a unit) :=
  d.map (continuous_normalize hn continuous_const continuous_id)

theorem translation_shrinks (good : Good V a) (d : Path unit unit) :
    Shrinks V (onlySum n) (translation hn a d) := by
  let w (t) := (d t).val
  have nw (t) : w t ≠ 0 := (d t).2
  have hw : Continuous w := d.continuous.subtype_val
  let s := fun r t => (⟨radial w r t,radial_ne nw r t⟩ : Punctured)
  let F := fun r t => normalize hn a (s r t)
  apply contract F
  · exact continuous_normalize hn continuous_const
      ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
        (hw.comp continuous_snd) |>.subtype_mk _)
  · intro r
    exact congrArg (normalize hn a) (show s r 1 = s r 0 by
      apply Subtype.ext
      change _ * (d 1).val = _ * (d 0).val
      rw [d.source,d.target])
  · intro t
    exact congrArg (normalize hn a) (show s initial t = d t from
      Subtype.ext (by change ((1:ℝ):ℂ) * w t = w t; simp))
  refine ⟨fun j => radial w (radius j),fun j => radial_ne nw _,radial_limit hw,?_⟩
  rintro (_|(_|b))
  · refine ⟨1,one_ne_zero,V.one_mem,by simp,fun t => ?_⟩
    simp [form,onlySum]
  · refine ⟨1,one_ne_zero,V.one_mem,by simp,fun t => ?_⟩
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
      simp only [form,onlySum,mem_singleton_iff,ite_true]
      change 1 = (∑ i, (shift a (s (radius j) (t j)).val).val i) / _
      rw [shift_sum hn]
      exact (div_self (radial_ne nw _ _)).symm)
  obtain ⟨nz,u,v⟩ := good.diff _ _ b.2
  refine ⟨_,nz,u,v,fun t => ?_⟩
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
    simp only [form,onlySum,mem_singleton_iff,Option.some.injEq,reduceCtorEq,ite_false,div_one]
    exact (shift_diff a (s (radius j) (t j)).val _ _).symm)

variable {a} {T : Reading (Colored H) Q}

theorem Bounds.surjective (B : Bounds V H m T) (good : Good V a) :
    Surjective (read (T.pull (slice H hn)) (Intermediate.mark H a)) := by
  apply slice_surj hn T (B.onto _)
  intro d
  exact B.translation (Diagonal.translation hn a d) (translation_shrinks hn a good d)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
