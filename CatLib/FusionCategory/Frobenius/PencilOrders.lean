/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:50:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FactorOrders

/-! # Orders of pencil monodromy on marked configurations -/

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
open ColoredBraid Sphere Motion
variable {ι : Type*} {w : Fin n → ι} {T : Reading (Colored (colorPerm w)) Q} {hn : 0 < n}

theorem around_move {X : Type} [TopologicalSpace X] (T : Reading X Q)
    (U : C(I × Circle,X)) {A B : C(Circle,X)}
    (u : ∀ t, U (0,t) = A t) (v : ∀ t, U (1,t) = B t)
    (e : around T B ^ m = 1) : around T A ^ m = 1 := by
  let r : Path (A 1) (B 1) := ⟨⟨fun t => U (t,1),
    U.continuous.comp (continuous_id.prodMk continuous_const)⟩,u 1,v 1⟩
  apply transfer T (q := travel B) (r := r) _ e
  refine ⟨⟨_,U.continuous.comp
    (continuous_fst.prodMk (round.continuous.comp continuous_snd))⟩,?_,?_,?_,?_⟩
  · intro t; change U (t,round 0) = U (t,1); rw [round.source]
  · intro t; exact v (round t)
  · intro t; exact u (round t)
  intro t; change U (t,round 1) = U (t,1); rw [round.target]

def merge (hn : 0 < n) (w : Fin n → ι) (a : Ordered n) (z : Punctured) :
    Colored (colorPerm w) := forget _ (normalize hn a z)

theorem continuous_merge {X : Type} [TopologicalSpace X] {a : X → Ordered n} {z : X → Punctured}
    (hn : 0 < n) (w : Fin n → ι) (u : Continuous a) (v : Continuous z) :
    Continuous fun t => merge hn w (a t) (z t) :=
  (forget _).continuous.comp (continuous_normalize hn u v)

theorem Orders.merged (h : Orders hn w m T) (a : C(Circle,Ordered n)) (z : C(Circle,Punctured))
    (F : C(Circle,Colored (colorPerm w))) (e : ∀ t, F t = merge hn w (a t) (z t))
    (hor : around (T.pull (horizontalMap hn w)) a ^ m = 1) : around T F ^ m = 1 := by
  let V : C(Circle × Circle,Colored (colorPerm w)) :=
    ⟨fun t => merge hn w (a t.1) (z t.2),continuous_merge hn w
      (a.continuous.comp continuous_fst) (z.continuous.comp continuous_snd)⟩
  let A : C(Circle,Colored (colorPerm w)) := ⟨fun t => V (t,1),
    V.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let B : C(Circle,Colored (colorPerm w)) := ⟨fun t => V (1,t),
    V.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine around_split T V (A := A) (B := B) (fun _ => rfl) (fun _ => rfl) (fun t => (e t).symm) ?_ ?_
  · obtain ⟨r⟩ := join_unit (z 1)
    let U : C(I × Circle,Colored (colorPerm w)) :=
      ⟨fun t => merge hn w (a t.2) (r t.1),continuous_merge hn w
        (a.continuous.comp continuous_snd) (r.continuous.comp continuous_fst)⟩
    apply around_move T U (B := (horizontalMap hn w).comp a) _ _ hor
    · intro t; change merge hn w (a t) (r 0) = _; rw [r.source]; rfl
    intro t; change merge hn w (a t) (r 1) = _; rw [r.target]; rfl
  have := PlaneConfiguration.pathConnectedSpace n
  let r := PathConnectedSpace.somePath (a 1) (origin n).val
  let U : C(I × Circle,Colored (colorPerm w)) :=
    ⟨fun t => merge hn w (r t.1) (z t.2),continuous_merge hn w
      (r.continuous.comp continuous_fst) (z.continuous.comp continuous_snd)⟩
  apply around_move T U (B := (vertical _ hn (basePoint w)).comp z) _ _ (h.translations (travel z))
  · intro t; change merge hn w (r 0) (z t) = _; rw [r.source]; rfl
  intro t; change merge hn w (r 1) (z t) = _; rw [r.target]; rfl

def total (a : Space n) : Punctured := ⟨_,a.2.2⟩

theorem continuous_total : Continuous (total (n := n)) :=
  (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val).subtype_mk _

theorem merge_total (a : Space n) (w : Fin n → ι) (hn : 0 < n) :
    forget (colorPerm w) a = merge hn w ⟨_,a.2.1⟩ (total a) := by
  apply congrArg (forget _)
  exact Subtype.ext (funext fun j => by simp [normalize,shift,total])

theorem Orders.pencil (h : Orders hn w m T) {b : Fin (n+1) → Form n} {i} {d : Space n}
    {P : Pencil b i d} {r} (l : P.Tiny r) :
    walk T ((travel (many (Pencil.path l) m)).map (forget _).continuous) = 1 := by
  change around (T.pull (forget (colorPerm w))) (many (Pencil.path l) m) = 1
  rw [around_many]
  exact h.merged (Pencil.orderedPath l) ((⟨total,continuous_total⟩ : C(Space n,Punctured)).comp (Pencil.path l))
    ((forget (colorPerm w)).comp (Pencil.path l)) (fun t => merge_total (Pencil.path l t) w hn)
    (Pencil.horizontal h.disks l)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
