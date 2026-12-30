/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:33:22 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionRing.Table.Relabel

/-! # Relabeling a marked realization

The numbering of simple objects can be changed independently of all
tensor, braided and ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v w

variable {n m : ℕ} {t : FusionTable n} {s : FusionTable m} {a b c d}

section
variable {k : Type w} [Field k] [IsAlgClosed k] {h : t.Laws a b}

/-- Pull an actual numbering back along a specified table isomorphism,
keeping the entire underlying category. -/
def Realization.relabelBy (P : Realization.{u,v,w} k h) (g : s.Laws c d)
    (e : Fin m ≃ Fin n) (he : ∀ i j l, s i j l = t (e i) (e j) (e l)) :
    Realization.{u,v,w} k g :=
  .ofTable k g P.C (e.trans P.labels) (by
    funext i j l
    change categoryTable k P.labels _ _ _ = _
    rw [P.table_eq]
    exact (he i j l).symm)

/-- Reindex the simple objects along a chosen witness of relabelability. -/
def Realization.relabel (P : Realization.{u,v,w} k h) (g : s.Laws c d)
    (e : Relabels t s) : Realization.{u,v,w} k g :=
  P.relabelBy g e.symm.choose e.symm.choose_spec

def BraidedRealization.relabel (P : BraidedRealization.{u,v,w} k h) (g : s.Laws c d)
    (e : Relabels t s) : BraidedRealization.{u,v,w} k g :=
  .mk (P.toRealization.relabel g e) (braiding := P.braiding)

def RibbonRealization.relabel (P : RibbonRealization.{u,v,w} k h) (g : s.Laws c d)
    (e : Relabels t s) : RibbonRealization.{u,v,w} k g :=
  .mk (P.toBraidedRealization.relabel g e) P.ribbon
end

end CatLib.FusionTable
