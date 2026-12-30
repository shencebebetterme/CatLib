/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:50 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.RootNumerator
public import CatLib.FusionCategory.Matrix.Fusion

/-! # Recoupling conventions for odd dihedral representation rules

Labels zero and one are the two linear characters. All other labels
have dimension two. We record twice each matrix entry as a single
monomial. The inverse table is checked independently against both
identity matrices, after rescaling the transposed entries by the
dimensions of the intermediate channels.
-/

@[expose] public section
namespace CatLib.Dihedral.Symbols
open FSymbol CategoryTheory

variable {r m : ℕ} [NeZero m] (N : Fin r → Fin r → Fin r → Prop)
    [∀ a b c, Decidable (N a b c)] (A B : RootTerm.Table r m)

def extend (a b c t x y : Fin r) : RootTerm m :=
  if N a b x ∧ N x c t ∧ N b c y ∧ N a y t then A a b c t x y else ⟨0,0⟩

def transpose (a b c t y x : Fin r) : RootTerm m :=
  let w := (A a b c t x y).bar
  if a.val ≥ 2 ∧ b.val ≥ 2 ∧ c.val ≥ 2 ∧ t.val ≥ 2 then
    if x.val < 2 ∧ y.val ≥ 2 then ⟨w.n / 2,w.p⟩
    else if x.val ≥ 2 ∧ y.val < 2 then ⟨w.n * 2,w.p⟩ else w
  else w

noncomputable def evaluate (z : ℂ) :=
  fun a b c t x y => RootTerm.eval z (A a b c t x y) / 2

omit [NeZero m] in
@[simp] theorem evaluate_apply (z : ℂ) (a b c t x y : Fin r) :
    evaluate A z a b c t x y = RootTerm.eval z (A a b c t x y) / 2 := rfl

theorem supported (z : ℂ) : Supported N (evaluate (extend N A) z) := by
  intro a b c t x y h
  by_contra hn
  simp [extend, hn] at h

variable {A B N} [NeZero r]

omit [∀ a b c, Decidable (N a b c)] in
theorem normalized (h : ∀ a c t, N a c t → A a 0 c t a c = ⟨2,0⟩)
    (z : ℂ) : Normalized N 0 (evaluate A z) := by
  intro a c t ht
  norm_num [h a c t ht]

omit [NeZero m] [NeZero r] in
private theorem scaled (A : RootTerm.Table r m) (z : ℂ) :
    RootTerm.scaled A 2 z = evaluate A z := by
  funext a b c d x y
  norm_num [RootTerm.scaled]

omit [NeZero r] [∀ a b c, Decidable (N a b c)] in
theorem pentagon {z : ℂ} (p : RootTerm.PentagonCheck N A 2)
    (hz : z ^ m = 1) (s : Supported N (evaluate A z)) : Pentagon (evaluate A z) := by
  rw [← scaled] at s ⊢
  exact p.pentagon hz s

omit [NeZero r] in
theorem isInverse {z : ℂ} (rows : RootTerm.Rows N A B 2) (cols : RootTerm.Columns N A B 2)
    (hz : z ^ m = 1) : IsInverse N (evaluate A z) (evaluate B z) := by
  simpa only [scaled] using RootTerm.isInverse rows cols (by decide) hz

theorem vacuum (z : ℂ)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩)
    (i : Fin r) :
    (if i.val < 2 then (1 : ℂ) else 2) * evaluate A z i i i i 0 0 = 1 := by
  simp only [evaluate_apply,f]
  split <;> norm_num

/-- The two linear characters have vacuum coefficient one. The
other labels have vacuum coefficient one half in both directions. -/
theorem rigid {z : ℂ} (h : FusionMat.Coherent N (evaluate A z) (evaluate B z) 0)
    (self : ∀ i, N i i 0)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩)
    (g : ∀ i, B i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩) :
    letI := FusionMat.monoidalCategory _ _ _ _ h
    Nonempty (RigidCategory (FusionMat.Obj ℂ (Fin r))) := by
  exact h.rigid id (fun _ => rfl) self (fun x => if x.val < 2 then 1 else 2)
    (vacuum z f) (vacuum z g)

def weight (a b _ : Fin r) : ℤ := if 2 ≤ a.val ∧ 2 ≤ b.val then 2 else 1

/-- A finite integer test on stored coefficients, including zero extension. -/
abbrev Weighted (A B : RootTerm.Table r m) :=
  ∀ a b c t x y, (A a b c t x y).n * weight a b x * weight x c t =
      (B a b c t y x).n * weight b c y * weight a y t ∧
    (B a b c t y x).p = -(A a b c t x y).p

/-- The weights cancel in the vacuum channel, so its inverse entry is
the conjugate of its forward entry even before evaluating the root. -/
theorem Weighted.inverse_vacuum (w : Weighted A B) (i : Fin r) :
    B i i i i 0 0 = (A i i i i 0 0).bar := by
  obtain ⟨n,p⟩ := w i i i i 0 0
  have nz : weight i i 0 ≠ 0 := by unfold weight; split <;> decide
  have hn : (A i i i i 0 0).n = (B i i i i 0 0).n := by
    apply mul_right_cancel₀ nz
    simpa only [show weight 0 i i = 1 by simp [weight],
      show weight i 0 i = 1 by simp [weight],mul_one] using n
  change (⟨(B i i i i 0 0).n,(B i i i i 0 0).p⟩ : RootTerm m) = _
  rw [← hn,p]
  rfl

/-- Coherence and a weighted inverse turn the single forward vacuum test
into both self-duality and the inverse vacuum test. -/
theorem Weighted.vacuum_data (w : Weighted A B) {z : ℂ}
    (h : FusionMat.Coherent N (evaluate A z) (evaluate B z) 0)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩) :
    (∀ i, N i i 0) ∧ (∀ i, B i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩) := by
  constructor
  · intro i
    exact (h.1 i i i i 0 0 (right_ne_zero_of_mul_eq_one (vacuum z f i))).1
  · intro i
    simp [w.inverse_vacuum i,f]

/-- A weighted inverse makes the forward vacuum test sufficient for rigidity. -/
theorem Weighted.rigid (w : Weighted A B) {z : ℂ}
    (h : FusionMat.Coherent N (evaluate A z) (evaluate B z) 0)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩) :
    letI := FusionMat.monoidalCategory _ _ _ _ h
    Nonempty (RigidCategory (FusionMat.Obj ℂ (Fin r))) := by
  obtain ⟨self,g⟩ := w.vacuum_data h f
  exact Dihedral.Symbols.rigid h self f g

end CatLib.Dihedral.Symbols
