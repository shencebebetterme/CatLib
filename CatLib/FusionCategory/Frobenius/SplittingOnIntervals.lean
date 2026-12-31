/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:42:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GlobalFiltration

/-! # Every crossing pair splits under a single global weight test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

variable [FiniteDimensional ℂ V]


theorem Coherent.reaches {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {T : Intervals G n} (w : Coherent T f)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n) :
    ∃ g h, Reach T f g ∧ Step T f a b c d g h := by
  obtain z|z := (Nat.zero_le a).eq_or_lt
  · subst a
    refine ⟨left T f 0 b c d,right T f 0 b c d,?_,ab,bc,cd,dn,fixes_left ab.le bc.le cd.le dn,
      w.fixes_right ab.le bc.le cd.le dn,w.edge ab.le bc.le cd.le dn⟩
    rw [left,w.same dn,mul_one]
    exact (Reach.interval w ab bc.le (cd.le.trans dn)).append (before ab.le) w
      (ab.trans bc) cd.le dn
  obtain ⟨u,v,g,h,t,l⟩ := w.walk z ab bc cd dn
  exact ⟨g,h,(l.reach.next l.first).next l.second,l.third⟩

theorem Bounds.travel (w : Bounds κ p ρ f) (k : Framed ρ f U) (m : radial U = 1)
    {g : GroupOf r n} (s : Reach (ordered r n) f g) : radial (ρ g * U) = 1 := by
  induction s with
  | one => rw [map_one,one_mul,m]
  | next _ e ih =>
    exact ((w.rotated k e.ab e.bc e.cd e.dn e.start e.finish e.move).2 ih).2

/-- Global semisimplicity and a single arithmetic comparison suffice.
The local subgroups need not be normal or have finite image. -/
theorem Testing.pairs (t : Testing κ p r n D f σ)
    (l : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (s : ρ.IsSemisimpleRepresentation) (k : Framed ρ f U) : Pairs ρ := by
  have w : Bounds κ p ρ f := ⟨t.coherent,t.weighted,l,av⟩
  obtain ⟨L,j,m⟩ := w.normal k t s
  intro a b c d ab bc cd dn
  obtain ⟨g,h,u,e⟩ := t.coherent.reaches ab bc cd dn
  exact ((w.rotated j ab bc cd dn e.start e.finish e.move).2 (w.travel j m u)).1

theorem Testing.splitting_iff (t : Testing κ p r n D f σ)
    (hr : 0 < r) (q : D.GoodPrime p) (l : PlaceContinuous κ.toRingHom ρ)
    (av : Avoids κ p ρ) (k : Framed ρ f U) :
    ρ.IsSemisimpleRepresentation ↔ Pairs ρ :=
  ⟨fun s => t.pairs l av s k,fun s =>
    t.framed_splitting hr l (D.suitable_of_primary q l (av.primary l)) av s k⟩

end Association

end CatLib.Frobenius.Growth
