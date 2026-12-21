/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:26:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Closed

/-! # Component counts and the single-component case during a sweep -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}
variable {f g h i : Block I}
variable {l r s t : List I} {m n : ℕ}
variable {p q : List I}

/-- A certificate after sweeping a prefix. The closed-component rule
records exactly the comparison needed for the converse test. -/
inductive Normal : Block I → ℕ → Prop
  | row {f : Block I} {n k} : Row f k → Forest f n → Normal f n
  | sink {f g : Block I} {n} {p q : List I} : Normal f n → Piece g →
      g.tgt = [] → f.src = p ++ q → Normal (strip p g q ≫ᵇ f) (n+1)
  | source {f g : Block I} {n} {p q : List I} : Normal f n → Piece g →
      g.src = [] → g.tgt ≠ [] → f.tgt = p ++ q → Normal (f ≫ᵇ strip p g q) (n+1)
  | closed {f g : Block I} {n} : Normal f n → Doubles g f →
      (n = 0 → Piece g) → Normal g (n+1)

theorem Normal.zero (H : Normal f 0) : f = 1 := by
  cases H with | row _ h => exact h.zero

theorem Normal.count_eq (H : Normal f n) : count f = 2^n := by
  induction H with
  | row _ h => exact h.count_eq
  | sink _ G v p ih => rw [add_sink G v p,ih,pow_succ]
  | source _ G v _ p ih => rw [add_source G v p,ih,pow_succ]
  | closed _ d _ ih => rw [d.count_eq,ih,pow_succ]

theorem Normal.one (H : Normal f 1) : Piece f := by
  cases H with
  | row _ h => exact h
  | sink h G v p => exact Forest.before (by rw [h.zero]; exact empty) G v p
  | source h G v _ p => exact Forest.after (by rw [h.zero]; exact empty) G v p
  | closed _ _ h => exact h rfl

def Occupied (f : Block I) := ∃ n, Normal f (n+1)

theorem Normal.birth (H : Normal f n) (G : Piece g) (v : g.src = []) (t : f.tgt = l ++ r) :
    Occupied (f ≫ᵇ strip l g r) := by
  by_cases z : g.tgt = []
  · exact ⟨_,.closed H (doubles_closed G v z t) (fun e =>
      Forest.after (by rw [show f = 1 from Normal.zero (e ▸ H)]; exact empty) G v t)⟩
  · exact ⟨_,.source H G v z t⟩

theorem Row.normal (H : Row f m) : ∃ n, Normal f n := by
  obtain ⟨_,h⟩ := H.forest
  exact ⟨_,.row H h⟩

theorem fill (H : Row f m) (K : Row g n) (D : Piece h) (v : h.src ≠ []) :
    Occupied (f * wires h.src * g ≫ᵇ strip f.tgt h g.tgt) := by
  by_cases t : h.tgt = []
  · obtain ⟨_,N⟩ := (H.mul K).normal
    have eq : (f * wires h.src * g ≫ᵇ strip f.tgt h g.tgt) =
        (strip f.src h g.src ≫ᵇ f * g) := by
      unfold strip
      rw [interchange (by simp) (by simp),interchange (by simp) (by simp),
        wires_right,wires_right,wires_left]
      conv_rhs => rhs; rw [← mul_one f,← wires_nil]
      rw [interchange (by simp [t]) (by simp),interchange (by simp) t,
        wires_left,wires_left,stack_wires t]
    rw [eq]
    exact ⟨_,.sink N D t (src_mul _ _)⟩
  · unfold strip
    rw [interchange (by simp) (by simp),interchange (by simp) (by simp),
      wires_right,wires_right,wires_left]
    obtain ⟨i,A⟩ := H.forest
    obtain ⟨j,B⟩ := K.forest
    have c := (A.mul D).mul B
    rw [Nat.add_right_comm i 1 j] at c
    exact ⟨_,.row ((H.mul (Row.single D v t)).mul K) c⟩

end Block
end CatLib.StringDiagram
