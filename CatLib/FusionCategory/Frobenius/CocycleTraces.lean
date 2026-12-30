/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:33:08 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace

/-! # Cancellation of coboundaries in a trace formula

Trace additivity for a finite-dimensional exact sequence, including
the four terms appearing in degree one. The splittings used in the
proof are only linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap

variable {k U V W X : Type} [Field k] [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup X] [Module k U] [Module k V] [Module k W] [Module k X]
  [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [FiniteDimensional k X]

theorem trace_exact (i : U →ₗ[k] V) (q : V →ₗ[k] W)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (ex : ∀ v, q v = 0 ↔ ∃ u, i u = v)
    {a : End k U} {b : End k V} {c : End k W}
    (l : ∀ u, b (i u) = i (a u)) (r : ∀ v, q (b v) = c (q v)) :
    trace k _ b = trace k _ a + trace k _ c := by
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr hq)
  let f := p ∘ₗ (LinearMap.id - s ∘ₗ q)
  have left (u) : p (i u) = u := DFunLike.congr_fun hp u
  have right (w) : q (s w) = w := DFunLike.congr_fun hs w
  have zero (u) : q (i u) = 0 := (ex _).mpr ⟨u,rfl⟩
  have split : b = i ∘ₗ (f ∘ₗ b) + s ∘ₗ (q ∘ₗ b) := by
    ext v
    obtain ⟨u,e⟩ := (ex (b v - s (q (b v)))).mp (by rw [map_sub,right,sub_self])
    change b v = i (p (b v - s (q (b v)))) + s (q (b v))
    rw [← e,left,e,sub_add_cancel]
  have ea : (f ∘ₗ b) ∘ₗ i = a := by
    ext u
    change p (b (i u) - s (q (b (i u)))) = a u
    rw [l,zero,map_zero,sub_zero,left]
  have ec : (q ∘ₗ b) ∘ₗ s = c := by
    ext w
    change q (b (s w)) = c w
    rw [r,right]
  rw [split,map_add,trace_comp_comm',trace_comp_comm' _ s,ea,ec]

theorem trace_exact_four (i : U →ₗ[k] V) (f : V →ₗ[k] W) (q : W →ₗ[k] X)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (ex : ∀ v, f v = 0 ↔ ∃ u, i u = v) (ey : ∀ w, q w = 0 ↔ ∃ v, f v = w)
    {a : End k U} {b : End k V} {c : End k W} {d : End k X}
    (l : ∀ u, b (i u) = i (a u)) (m : ∀ v, f (b v) = c (f v)) (r : ∀ w, q (c w) = d (q w)) :
    trace k _ b - trace k _ c = trace k _ a - trace k _ d := by
  let t : End k (range f) := c.restrict (fun _ ⟨v,hv⟩ => ⟨b v, (m v).trans (congrArg c hv)⟩)
  have eb : trace k _ b = trace k _ a + trace k _ t := by
    refine trace_exact i f.rangeRestrict hi ?_ ?_ l (fun v => Subtype.ext (m v))
    · rintro ⟨_,v,rfl⟩
      exact ⟨v,rfl⟩
    intro v
    rw [← ex]
    exact Subtype.ext_iff
  have ec : trace k _ c = trace k _ t + trace k _ d := by
    refine trace_exact (range f).subtype q Subtype.val_injective hq ?_ (fun _ => rfl) r
    intro w
    rw [ey]
    exact ⟨fun h => ⟨⟨w,h⟩,rfl⟩,fun ⟨y,e⟩ => e ▸ y.property⟩
  rw [eb,ec]
  abel

end CatLib.Frobenius.External.Companion
