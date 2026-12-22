/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:25:22 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Reverse
public import CatLib.FusionCategory.Fermionic.Fiber
public import CatLib.FusionCategory.Fermionic.SuperCenter

/-! # Doubling a minimal extension of a self-reverse fermionic sector -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink Fermionic
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {r : RibbonStructure B.C}
local notation "L" => SimpleClass B.C
local notation "T" => twistScalar ℂ r
variable {n : ℕ} {x : SimpleClass B.C} {q D : ℂ}

open Witt

/-- A braided equivalence with the reverse supplies a second minimal
extension of the very same slightly degenerate category. -/
theorem double_of_reverse {X : Witt.Model ℂ} (h : Extends B X)
    (e : LinearBraidedEquivalence ℂ B.C B.reverse.C) :
    ∃ i : Fin 16, 2 • classOf X = i.val • classOf Ising.model := by
  have k : Extends B X.reverse := by
    obtain ⟨j,v⟩ := h
    let l : LinearBraidedEmbedding ℂ B.C B.reverse.C :=
      { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
    exact ⟨l.trans (reversed (B:=B) (Y:=X) j),
      (SuperWitt.isMinimalExtension_iff _).mpr ((SuperWitt.isMinimalExtension_iff j).mp v)⟩
  obtain ⟨i,u,_⟩ := (k.spectrum (classOf X)).mp ⟨X,h,rfl⟩
  rw [reverse_class] at u
  exact ⟨i,by rw [two_smul]; exact (eq_neg_add_iff_add_eq.mp u)⟩

/-- A categorical route to the Ising subgroup using the vector graph.
The hypotheses concern only the fusion rules, twists and dimension of
the generator inside the slightly degenerate subcategory. -/
theorem double {X : Witt.Model ℂ} (h : Extends B X) (p : PositiveRibbon r)
    (V : VectorData n x r q D (q^2) 1) :
    ∃ i : Fin 16, 2 • classOf X = i.val • classOf Ising.model := by
  obtain ⟨F,l,⟨b⟩⟩ := Reflection.equivalence (B:=B) (ofSuperCenter B.base p) V
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products F.functor
  exact double_of_reverse h { equiv := F, linear := l, braided := b }

end CatLib.WZW.OrthogonalDiagram
