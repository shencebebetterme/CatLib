/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:40:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionSlots

/-! # Removing the final meridian denominator

In a diagram with one output and one input of the same color, joining
copies in a chain gives powers of the open matrix. Only the final
closure requires the meridian factor δ, independently of the length.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {E : Type} [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]
    {k : Type} [Field k]

abbrev Atoms {E : Type} (D : E → Type) (k : Type) :=
  Finset E → Finset E → Table D k → Prop

inductive Diagram (A : Atoms D k) (δ : k) (w : AbsoluteValue k ℝ≥0) :
    Finset E → Finset E → Table D k → Prop where
  | atom {O I f} (a : A O I f) (h : Supported O I f) : Diagram A δ w O I f
  | scalar {a : k} (h : w a ≤ 1) : Diagram A δ w ∅ ∅ (fun _ _ => a)
  | scale {O I f} {a : k} (ha : w a ≤ 1) (h : Diagram A δ w O I f) :
      Diagram A δ w O I (a • f)
  | join {O I R S f g} (e : E) (ho : e ∈ O) (hi : e ∈ S)
      (h₁ : Disjoint (O.erase e) R) (h₂ : Disjoint I (S.erase e))
      (hf : Diagram A δ w O I f) (hg : Diagram A δ w R S g) :
      Diagram A δ w (O.erase e ∪ R) (I ∪ S.erase e) (Contraction.join e f g)
  | loop {O I f} (e : E) (ho : e ∈ O) (hi : e ∈ I)
      (hf : Diagram A δ w O I f) :
      Diagram A δ w (O.erase e) (I.erase e) (δ • Contraction.loop e f)

variable {A : Atoms D k} {δ : k} {w : AbsoluteValue k ℝ≥0}
    {O I R S : Finset E} {f g : Table D k} {e : E}

def Closed (A : Atoms D k) (δ : k) (w : AbsoluteValue k ℝ≥0) :=
  ∀ f, Diagram A δ w ∅ ∅ f → ∀ x y, w (f x y) ≤ 1


theorem Diagram.supported (h : Diagram A δ w O I f) : Supported O I f := by
  induction h with
  | atom _ h => exact h
  | scalar _ => exact fun _ _ => rfl
  | scale _ _ ih => exact ih.scale _
  | join _ _ _ _ _ _ _ ih jh => exact ih.join jh _
  | loop _ _ _ _ ih => exact Supported.scale (ih.loop _) _

def corner (e : E) (f : Table D k) (x y : Labels D) : Matrix (D e) (D e) k :=
  Matrix.of fun i j => f (update x e i) (update y e j)

theorem corner_join (e : E) (x y : Labels D) :
    corner e (join e f g) x y = corner e g x y * corner e f x y := by
  ext i j
  simp only [Matrix.mul_apply,corner,Matrix.of_apply,join,update_idem]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Diagram.chain (h : Diagram A δ w {e} {e} f) (n : ℕ) (hn : 0 < n) :
    ∃ g, Diagram A δ w {e} {e} g ∧ ∀ x y,
      corner e g x y = (corner e f x y) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨f,h,fun _ _ => (pow_one _).symm⟩
    obtain ⟨g,hg,he⟩ := ih (Nat.pos_of_ne_zero h0)
    have hj := Diagram.join e (Finset.mem_singleton_self e) (Finset.mem_singleton_self e)
      (by simp) (by simp) h hg
    refine ⟨Contraction.join e f g,by simpa using hj,fun x y => ?_⟩
    rw [corner_join,he,pow_succ]

variable [IsAlgClosed k] [CharZero k]

theorem last_loop (hc : Closed A δ w) (hw : IsNonarchimedean w) (hd : δ ≠ 0)
    (h : Diagram A δ w {e} {e} f) (x y : Labels D) :
    w (loop e f x y) ≤ 1 := by
  let M := corner e f x y
  let T := Matrix.toLin' M
  have hp : ∀ n : ℕ, 0 < n → w (δ * LinearMap.trace k _ (T ^ n)) ≤ 1 := by
    intro n hn
    obtain ⟨g,hg,he⟩ := h.chain n hn
    have hh : Diagram A δ w ∅ ∅ (δ • loop e g) := by
      simpa using (Diagram.loop e (by simp) (by simp) hg)
    rw [show T ^ n = Matrix.toLin' (M ^ n) from (M.toLin'_pow n).symm,
      Matrix.trace_toLin'_eq,show M ^ n = corner e g x y from (he x y).symm]
    exact hc _ hh x y
  have ht := (CyclicContraction.cycle_le_one T w hw hd hp).2 1
  rw [pow_one,show T = Matrix.toLin' M from rfl,Matrix.trace_toLin'_eq] at ht
  exact ht

end CatLib.Frobenius.Contraction
