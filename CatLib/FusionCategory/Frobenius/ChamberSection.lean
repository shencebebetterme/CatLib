/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:47:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SectionExchange
public import CatLib.FusionCategory.Frobenius.FramedPullback
public import CatLib.FusionCategory.Frobenius.CutSemisimple

/-! # Path coordinates for the genus-zero pullback theorem

The objects in a real chamber are indexed by sets of noncrossing
diagonals. Only the corners are used here. A boundary curve fixes one
diagonal and changes the other inside the remaining quadrilateral.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere Disk
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n r : ℕ} {w : Fin n → I}
    (A : Rep.{0} ℂ (Colored r w))


abbrev Diagonal := Fin 5 × Fin 5
abbrev Flag := Finset Diagonal

def diagonal (p : Diagonal) : Prop :=
  p.1.val + 1 < p.2.val ∧ p.2.val < p.1.val + 4

def crosses (p q : Diagonal) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

structure Edge (s x y : Diagonal) : Prop where
  seam : diagonal s
  start : diagonal x
  finish : diagonal y
  alternate : crosses x y
  left : ¬ crosses s x
  right : ¬ crosses s y

def ends (s x y : Diagonal) : Bool → Flag
  | false => {s,x}
  | true => {s,y}

/-- Choose the five consecutive packets and transport from a disk chart.
The first packet contains the outside mark. -/
structure Chart (n : ℕ) where
  braid : GroupOn n
  cut : Fin 5 → ℕ
  positive : 0 < cut 0
  ordered : StrictMono cut
  bound : cut 4 ≤ n

def turn (r : ℕ) (w : Fin n → I) (a : Chart n) (p : Diagonal) :=
  Cuts.loop r w a.braid (a.cut p.1) (a.cut p.2)

/-- Path-coordinate form of gluing and functoriality. The two maps
of stacks are the attachment and the map forgetting frames. All
pullbacks use honest local systems, including the finite frame group.
No assertion is made about an alternating sum of integrals. -/
def Gluing (S : Sections A r) (a : Chart n) (ω : Integral A Flag) : Prop :=
  ∀ s x y, Edge s x y →
    ∃ (F : Type) (_ : CommGroup F) (_ : Fintype F)
      (ι : F × Ordered r 4 →* Colored r w),
      ι (1,Four.zero r) = turn r w a x ∧ ι (1,Four.one r) = turn r w a y ∧
      ∀ f sf, Nonempty (Pullbacks ω (ends s x y) ι (S.form f sf).toIntegral)

/-- The instances of Godfard [15, §2] and [16, Thm. 4.27, Rem. 5.4]
used here, expressed in genus-zero path coordinates. -/
def CanonicalForms : Prop :=
  ∃ S : Sections A r, ∀ a : Chart n, ∃ ω : Integral A Flag, Gluing A S a ω

end CatLib.Frobenius.Hodge
