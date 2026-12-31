/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:26:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedConjugacy

/-! # Specializing families of undetected classes while varying one trace -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000


open Sphere Growth Growth.Association Growth.Association.Blocks External.Companion groupCohomology
variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ π : Representation ℂ (Ordered r n) V}

def NumberFailure (π : Representation ℂ (Ordered r n) V) : Prop :=
  π.IsIrreducible ∧ ∃ b : cocycles₁ (Rep.of π), NumberCocycle b ∧ OnFaces b ∧ H1π _ b ≠ 0

theorem NumberFailure.failed (h : NumberFailure π) : Undetected π := by
  obtain ⟨_,b,_,t,v⟩ := h
  exact ⟨b,t,v⟩

theorem NumberFailure.linear (h : NumberFailure π) : NumberAction π := by
  obtain ⟨_,_,t,_⟩ := h
  exact t.linear

theorem specialized_undetected (i : π.IsIrreducible) (h : Undetected π) :
    ∀ᶠ s in atTop, NumberFailure (action s π) := by
  have := ordered_fg r n
  obtain ⟨b,t,v⟩ := h
  filter_upwards [action_simple i,number_cocycle b,specialized_faces b,nonzero_class b]
    with s j m k w
  exact ⟨j,_,m,k.mpr t,w.mpr v⟩

theorem avoid_trace {g : Ordered r n} {S : Set ℂ} (fin : S.Finite) (out : character π g ∉ S) :
    ∀ᶠ s in atTop, character (action s π) g ∉ S := by
  have := ordered_fg r n
  have := fin.to_subtype
  have k : ∀ x : S, character π g ≠ x.val := fun x e => out (e.symm ▸ x.property)
  filter_upwards [(action_tracks π).trace.eq,eventually_all.mpr fun x : S => avoid (k x)]
    with s h w t
  exact w ⟨_,t⟩ (h g)

theorem keep_intervals (m : NumberAction τ) (k : SameData τ π) :
    ∀ᶠ s in atTop, ∀ a b, a ≤ b → b ≤ n → ∃ L : End ℂ V, IsUnit L ∧
      L * action s π (meridian r n a b) = τ (meridian r n a b) * L := by
  have := ordered_fg r n
  let J := {a : Fin (n+1) × Fin (n+1) // a.1.val ≤ a.2.val}
  filter_upwards [m.fixed,eventually_all.mpr fun a : J =>
    keep_conjugacy (k.2.2.2.2 a.val.1 a.val.2 a.property (by omega))] with s e w
  intro a b ab bn
  have t := w ⟨(⟨a,by omega⟩,⟨b,by omega⟩),ab⟩
  rwa [e] at t

/-- The alternatives in the conclusion can all be witnessed over
number fields, with the conjugacy classes of the original intervals. -/
theorem number_variations (size : 5 ≤ n) (i : τ.IsIrreducible) (m : NumberAction τ)
    {g : Ordered r n}
    (varies : {x : ℂ | ∃ π, SameData τ π ∧ Undetected π ∧ character π g = x}.Infinite) :
    {x : ℂ | ∃ π, SameData τ π ∧ NumberFailure π ∧ character π g = x}.Infinite := by
  intro finite
  apply varies
  refine finite.subset ?_
  rintro x ⟨π,k,h,rfl⟩
  by_contra out
  have := ordered_fg r n
  obtain ⟨s,fail,q,y⟩ := ((specialized_undetected (k.2.2.1 i) h).and
    ((keep_intervals m k).and (avoid_trace finite out))).exists
  apply y
  refine ⟨action s π,⟨fail.failed.no_fan size,?_,fun _ => fail.1,?_,q⟩,fail,rfl⟩
  · rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have := fail.1
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) (action s π).asModule := inferInstance
    infer_instance
  rw [span_operators _ fail.1,span_operators _ i]

end CatLib.Frobenius.AlgebraicPoints
