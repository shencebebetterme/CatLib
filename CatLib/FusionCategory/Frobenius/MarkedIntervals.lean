/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:13:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompatibleMarkings

/-! # Reading a marked crossing from its ordered coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {τ : Representation ℂ (Colored r w) V} {S : Hodge.FourForms V r}
    {x : GroupOn n} {q : cocycles₁ (Rep.of τ)} {v : GroupOf r n → V}
    {g h : GroupOf r n}

theorem Potential.marked (t : Potential S f (τ.comp (Cuts.chartMap r w x))
    (restrict q (Cuts.chartMap r w x)) v)
    (e : Reach (ordered r n) f g) (u : Step (ordered r n) f a b c d g h) :
    View S τ q (Cuts.loop r w x (n-c) (n-a)) (Cuts.loop r w x (n-d) (n-b)) (v g - v h) :=
  View.push (Cuts.chartMap r w x) (t.along e u)

theorem Compatible.slice (t : Compatible S f (τ.comp (Cuts.chartMap r w x)))
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cn : c ≤ n) :
    ∃ v : V, View S τ (0 : cocycles₁ (Rep.of τ))
      (Cuts.loop r w x (n-c) (n-a)) (Cuts.loop r w x (n-b) n) v := by
  let T := ordered r n
  have s := t.coherent
  have h : Reach T f (left T f 0 a b c) := by
    rw [left,s.same cn,mul_one]
    exact (Reach.interval s ha ab.le (by omega)).append (before ha.le)
      s (by omega) bc.le cn
  have m : Step T f 0 a b c (left T f 0 a b c) (right T f 0 a b c) :=
    ⟨ha,ab,bc,cn,fixes_left ha.le ab.le bc.le cn,
      s.fixes_right ha.le ab.le bc.le cn,s.edge ha.le ab.le bc.le cn⟩
  obtain ⟨v,p⟩ := t.lifts (restrict (0 : cocycles₁ (Rep.of τ)) (Cuts.chartMap r w x))
  exact ⟨_,(p.marked (q := 0) h m).reverse⟩

variable [Fintype I] [Fintype J] (e : I ≃ J)

theorem slices {σ : Representation ℂ (Colored r w) V} {D : Hodge.FourForms (Module.Dual ℂ V) r}
    (t : ∀ x, Compatible D f (σ.dual.comp (Cuts.chartMap r w x))) : SliceSemisimple e σ := by
  intro a b d k h
  obtain ⟨x,i,j,l,hi,ij,jl,ln,u,v⟩ := Cuts.positions (r := r) e (letters a) (letters b)
    (letters d) (letters k) h.1 h.2.1 h.2.2.1 h.2.2.2.1 (Classical.choice (active_order e a b d k h))
  obtain ⟨_,p⟩ := (t x).slice (a := n-l) (b := n-j) (c := n-i)
    (by omega) (by omega) (by omega) (by omega)
  rw [show n-(n-i)=i by omega,show n-(n-l)=l by omega,show n-(n-j)=j by omega] at p
  exact p.semi (standard e r a b d k h) u v

end Association

end CatLib.Frobenius.Growth
