/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:11:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedPentagon
public import CatLib.FusionCategory.Frobenius.BoundaryWordBound
public import CatLib.FusionCategory.Frobenius.WeightedPentagon

/-! # Five-point primitives from ordered transport -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

variable {τ : Representation ℂ (Ordered r n) V} {z : cocycles₁ (Rep.of τ)}

/-- A pair of primitives with the prescribed difference for one rotation. -/
structure Joint (S : FourForms V r) (τ : Representation ℂ (Ordered r n) V)
    (z : cocycles₁ (Rep.of τ)) (x y : Ordered r n) (u v : V) : Prop where
  start : τ x u - u = z x
  finish : τ y v - v = z y
  gap : View S τ z x y (u - v)

theorem Joint.reverse {x y : Ordered r n} {u v : V} (h : Joint S τ z x y u v) :
    Joint S τ z y x v u :=
  ⟨h.finish,h.start,by rw [← neg_sub]; exact h.gap.reverse⟩

theorem Potential.joint {g h : GroupOf r n} {v : GroupOf r n → V} (p : Potential S f τ z v)
    (u : Reach (ordered r n) f g) (e : Step (ordered r n) f a b c d g h) :
    Joint S τ z (meridian r n a c) (meridian r n b d) (v g) (v h) :=
  ⟨p.fixed u (e.ab.trans e.bc).le (e.cd.le.trans e.dn) e.start,
    p.fixed (u.next e) (e.bc.trans e.cd).le e.dn e.finish,p.along u e⟩

open Hodge.Polygon Hodge.Weighted

/-- Read the five vertices of a walk in the chart. In order these are
the flags SQ, TQ, TR, PR, SP. -/
def atFlag (u v w z t : V) (s : Flag) : V :=
  if P ∈ s then (if S₀ ∈ s then t else z)
  else if Q ∈ s then (if S₀ ∈ s then u else v) else w

variable {σ : Representation ℂ (Ordered r 5) V} {b₀ : cocycles₁ (Rep.of σ)}

theorem Potential.joints {v : GroupOf r 5 → V} (p : Potential S f σ b₀ v)
    (h : Coherent (ordered r 5) f) :
    ∃ u : Flag → V, ∀ e : Side,
      Joint S σ b₀ (x r e) (y r e) (u (Weighted.first e)) (u (last e)) := by
  obtain ⟨a,b,c,d,t,k⟩ := h.walk (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let u := atFlag (v a) (v b) (v c) (v d) (v t)
  have j (i : Fin 5) : Joint S σ b₀ (x r (fiveSides i)) (y r (fiveSides i))
      (u (Weighted.first (fiveSides i))) (u (last (fiveSides i))) := by
    have m := k.reach.next k.first
    fin_cases i
    · exact (p.joint k.reach k.fourth).reverse
    · exact (p.joint m k.second).reverse
    · exact (p.joint (k.reach.next k.fourth) k.fifth).reverse
    · exact (p.joint k.reach k.first).reverse
    exact p.joint (m.next k.second) k.third
  refine ⟨u,fun e => ?_⟩
  obtain ⟨⟨i,(_|_)⟩,rfl⟩ := directed_onto e
  · exact j i
  exact (j i).reverse

theorem Compatible.chamber (h : Compatible S f σ) :
    Hodge.Compatible S σ Five.chart := by
  obtain ⟨_,p⟩ := h.lifts 0
  obtain ⟨_,j⟩ := p.joints h.coherent
  have s : EdgeSemisimple σ Five.chart := by
    intro k l m e
    exact (j ⟨(k,l,m),e⟩).gap.semi _ (Five.chart.endpoints r e).1 (Five.chart.endpoints r e).2
  refine (Hodge.compatible_iff S σ Five.chart).mpr ⟨s,fun b => ?_⟩
  obtain ⟨_,q⟩ := h.lifts b
  obtain ⟨u,g⟩ := q.joints h.coherent
  refine ⟨u,?_⟩
  intro k l m e
  have w := g ⟨(k,l,m),e⟩
  refine ⟨w.start,w.finish,?_⟩
  obtain ⟨p,x,y,t,v⟩ := w.gap
  have eq : p = Five.chart.edge r e := Four.hom_ext
    (x.trans (Five.chart.endpoints r e).1.symm) (y.trans (Five.chart.endpoints r e).2.symm)
  subst p
  exact v.symm

end Association

end CatLib.Frobenius.Growth
