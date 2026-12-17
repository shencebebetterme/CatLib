/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:21:58 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.CircuitReduction
public import CatLib.RepresentationTheory.OrientedBrauer.FiniteHom
public import CatLib.RepresentationTheory.OrientedBrauer.TraceWeights

/-! # New summands and shorter rows

On a summand orthogonal to shorter rows, endomorphisms of the ambient
row are detected by shuffles, both after and before the retract maps.
We allow either color on intermediate signed rows, then normalize
their colors using the chosen form.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m : List Bool}
local notation "w" => word t σ
local notation "I" => inclusion (Word t σ)

/-- A summand orthogonal in both directions to every shorter row. -/
def NewAt (V : Completed t σ) (l : List Bool) : Prop :=
  ∀ m : List Bool, Canonical σ m → m.length < l.length →
    (∀ a : V ⟶ (I).obj (w m), a = 0) ∧ (∀ b : (I).obj (w m) ⟶ V, b = 0)

theorem length_normalized (t : k) (σ : Option k) (l : List Bool) :
    (prepend σ (word t σ l).boundary []).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;> cases σ <;> exact congrArg Nat.succ ih

theorem NewAt.all_rows {V : Completed t σ} (h : NewAt V l) (lt : m.length < l.length) :
    (∀ a : V ⟶ (I).obj (w m), a = 0) ∧ (∀ b : (I).obj (w m) ⟶ V, b = 0) := by
  let e := (I).mapIso (rowIso (w m))
  obtain ⟨i,j⟩ := h _ (canonical_prepend σ (w m).boundary (l := []) (by simp [Canonical]))
    (by rw [length_normalized]; exact lt)
  constructor
  · intro a
    apply (cancel_mono e.hom).mp
    rw [i (a ≫ e.hom), zero_comp]
  · intro b
    apply (cancel_epi e.inv).mp
    rw [j (e.inv ≫ b), comp_zero]

/-- A single shuffle or a map factoring through a shorter row. -/
def PermOrShort (f : w l ⟶ w m) : Prop :=
  Shuffle f ∨ ∃ (r : List Bool) (a : w l ⟶ w r) (b : w r ⟶ w m),
    r.length < l.length ∧ f = a ≫ b

theorem Reduced.mem_span {f : w l ⟶ w m} (h : Reduced f) (e : l.length = m.length) :
    f ∈ Submodule.span k {g : w l ⟶ w m | PermOrShort g} := by
  induction h with
  | perm p => exact Submodule.subset_span (Or.inl p)
  | short lt a b => exact Submodule.subset_span (Or.inr ⟨_,a,b,lt,rfl⟩)
  | @pair _ _ a b _ p _ =>
    have z := p.length
    exact Submodule.subset_span (Or.inr ⟨_,a,b,by omega,rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ i j => exact Submodule.add_mem _ (i e) (j e)
  | smul c _ i => exact Submodule.smul_mem _ _ (i e)

end CatLib.OrientedBrauer
