/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:23:25 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAAdjoint
public import CatLib.Models.WZW.Fields.TypeBAdjoint
public import CatLib.Models.WZW.Fields.TypeCAdjoint
public import CatLib.Models.WZW.Fields.TypeDAdjoint
public import CatLib.Models.WZW.Fields.TypeE6Adjoint
public import CatLib.Models.WZW.Fields.TypeE7Adjoint
public import CatLib.Models.WZW.Fields.TypeE8Adjoint
public import CatLib.Models.WZW.Fields.TypeFAdjoint
public import CatLib.Models.WZW.Fields.TypeGAdjoint

/-! # Adjoint generation and dimension fields of individual WZW labels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000
variable {t : DynkinType} {k : ℕ}

/-- Lemma 4.2 on the support of a fusion subcategory. -/
theorem adjoint_support (hk : 1 ≤ k) (u : k ≠ 2) {a : Weight t k} (p : a.qdim ≠ 1)
    (S : Weight t k → Prop) (s : FusionClosed S) (m : S a) : ∀ b, Diagonal S b := by
  have ne : a ≠ Weight.vacuum t k := fun e => p (by rw [e]; simp)
  cases t with
  | A n hn => exact TypeA.adjoint hn hk p S s m
  | B n hn => exact TypeB.adjoint hn hk u p S s m
  | C n hn => exact TypeC.adjoint hn hk p S s m
  | D n hn => exact TypeD.adjoint hn hk u p S s m
  | E₆ => exact TypeE6.adjoint hk p S s m
  | E₇ => exact TypeE7.adjoint hk u p S s m
  | E₈ => exact SimpleGraph.adjoint (TypeE8.simple_graph u) s _ m ne
  | F₄ => exact SimpleGraph.adjoint (TypeF.simple_graph hk) s _ m ne
  | G₂ => exact SimpleGraph.adjoint (TypeG.simple_graph hk) s _ m ne

local notation "R" => fusionBasedRingData (C := W t k) ℂ

/-- Proposition 4.3. Only type E₇ at level two is excluded. -/
theorem label_trichotomy [Fintype (SimpleClass (W t k))] (hk : 1 ≤ k)
    (except : t = E₇ → k ≠ 2) (a : Weight t k) :
    a.labelField = ⊥ ∨ a.labelField = (R).globalFPField ∨ a.labelField = (R).simpleFPField := by
  cases t with
  | A n hn => exact TypeA.label_trichotomy hn hk a
  | B n hn => exact TypeB.label_trichotomy hn hk a
  | C n hn => exact TypeC.label_trichotomy hn hk a
  | D n hn => exact TypeD.label_trichotomy hn hk a
  | E₆ => exact TypeE6.label_trichotomy hk a
  | E₇ => exact TypeE7.label_trichotomy hk (except rfl) a
  | E₈ => exact (TypeE8.labels hk a).imp_right Or.inr
  | F₄ => exact (SimpleGraph.labels (TypeF.simple_graph hk) a).imp_right Or.inr
  | G₂ => exact (SimpleGraph.labels (TypeG.simple_graph hk) a).imp_right Or.inr

end CatLib.WZW
