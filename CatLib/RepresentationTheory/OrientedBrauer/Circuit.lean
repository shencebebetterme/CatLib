/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:38:17 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Straightening
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Linear circuits of elementary oriented Brauer moves -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "M" => Matching (dualColor σ)

/-- Linear combinations of serial circuits of elementary moves. -/
inductive Circuit : ∀ {l m}, (w l ⟶ w m) → Prop
  | step {l m} (g : Gate σ l m) : Circuit (g.run t)
  | comp {l m n} {f : w l ⟶ w m} {g : w m ⟶ w n} :
      Circuit f → Circuit g → Circuit (f ≫ g)
  | zero {l m} : Circuit (0 : w l ⟶ w m)
  | add {l m} {f g : w l ⟶ w m} : Circuit f → Circuit g → Circuit (f + g)
  | smul {l m} (c : k) {f : w l ⟶ w m} : Circuit f → Circuit (c • f)

namespace Circuit

theorem id (l : List Bool) : Circuit (𝟙 (w l)) := step (Gate.stay _)

theorem under {l m : List Bool} {f : word t σ l ⟶ word t σ m} (x : Bool) (h : Circuit (t := t) (σ := σ) (l := l) (m := m) f) :
    Circuit (l := x :: l) (m := x :: m) (V x ◁ f) := by
  induction h with
  | step g => exact step (g.under x)
  | comp _ _ i j => rw [whiskerLeft_comp]; exact i.comp j
  | zero => rw [MonoidalPreadditive.whiskerLeft_zero]; exact .zero
  | add _ _ i j => rw [MonoidalPreadditive.whiskerLeft_add]; exact .add i j
  | smul c _ i => rw [MonoidalLinear.whiskerLeft_smul]; exact .smul c i

end Circuit

/-- The subspace of diagrams obtained by joining up the output row. -/
def cups (t : k) (σ : Option k) (l : List Bool) :
    Submodule k (𝟙_ (Word t σ) ⟶ word t σ l) :=
  Submodule.span k (Set.range (Matching.value t σ))

theorem value_mem {l} (a : M l) : a.value t σ ∈ cups t σ l :=
  Submodule.subset_span ⟨a,rfl⟩


/-- Every elementary gate preserves the span, hence so does a linear circuit. -/
theorem Circuit.preserves {l m : List Bool} {f : word t σ l ⟶ word t σ m} (h : Circuit (t := t) (σ := σ) (l := l) (m := m) f) {a : 𝟙_ (Word t σ) ⟶ w l}
    (e : a ∈ cups t σ l) : a ≫ f ∈ cups t σ m := by
  induction h with
  | @step l m g =>
    induction e using Submodule.span_induction with
    | mem f r =>
      obtain ⟨a,rfl⟩ := r
      obtain ⟨b,c,hb⟩ := g.straightens t a
      rw [hb]
      exact Submodule.smul_mem _ _ (value_mem b)
    | zero => simp
    | add x y _ _ i j =>
      rw [Preadditive.add_comp]
      exact Submodule.add_mem _ i j
    | smul c a _ i =>
      rw [Linear.smul_comp]
      exact Submodule.smul_mem _ c i
  | comp _ _ i j => rw [← Category.assoc]; exact j (i e)
  | zero => simp
  | add _ _ i j => rw [Preadditive.comp_add]; exact Submodule.add_mem _ (i e) (j e)
  | smul c _ i => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c (i e)

end CatLib.OrientedBrauer
