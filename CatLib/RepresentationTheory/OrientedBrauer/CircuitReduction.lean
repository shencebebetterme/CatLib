/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:20:56 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ArcReduction

/-! # Reduction of endomorphisms modulo shorter rows

Track a sequence of gates by its open pairs. Once a path drops below
its input length its value factors through a shorter row. Otherwise a
path returning to its starting length reduces to a scalar times a
shuffle. The argument is linear throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {t : k} {σ : Option k} {l m n : List Bool}
local notation "w" => word t σ

/-- A linear combination of shuffles with open pairs and maps through
shorter rows. -/
inductive Reduced : ∀ {l m}, (w l ⟶ w m) → Prop
  | perm {l m : List Bool} {f : w l ⟶ w m} (h : Shuffle f) : Reduced f
  | short {l m n : List Bool} (h : m.length < l.length) (f : w l ⟶ w m) (g : w m ⟶ w n) :
      Reduced (f ≫ g)
  | pair {l m n : List Bool} {f : w l ⟶ w m} {g : w m ⟶ w n} (h : Reduced f) (p : AddsArc g) :
      Reduced (f ≫ g)
  | zero {l m : List Bool} : Reduced (0 : w l ⟶ w m)
  | add {l m : List Bool} {f g : w l ⟶ w m} (h : Reduced f) (e : Reduced g) : Reduced (f + g)
  | smul {l m : List Bool} {f : w l ⟶ w m} (c : k) (h : Reduced f) : Reduced (c • f)

namespace Reduced

private theorem post_shuffle_bounded {f : w l ⟶ w m} {g : w m ⟶ w n}
    (h : Reduced f) (p : Shuffle g) (d : ℕ) (lt : m.length < d)
    (ih : ∀ {a b c : List Bool} {u : w a ⟶ w b}, b.length < d →
      Reduced u → ∀ q : Gate σ b c, Reduced (u ≫ q.run t)) : Reduced (f ≫ g) := by
  induction p generalizing l with
  | id => rw [Category.comp_id]; exact h
  | step q _ => exact ih lt h q
  | comp p _ i j =>
    rw [← Category.assoc]
    exact j (i h lt) (p.length ▸ lt)

/-- Pull a final gate back across every trailing open pair. -/
theorem post_gate {f : w l ⟶ w m} (h : Reduced f) (p : Gate σ m n) :
    Reduced (f ≫ p.run t) := by
  suffices ∀ d : ℕ, ∀ {a b c : List Bool} {u : w a ⟶ w b}, b.length < d →
      Reduced u → ∀ q : Gate σ b c, Reduced (u ≫ q.run t) from
    this _ (Nat.lt_succ_self _) h p
  intro d
  induction d with
  | zero => intro a b c u lt; omega
  | succ d ih =>
    intro a b c u lt e q
    induction e generalizing c with
    | @perm m f p =>
      rcases lt_trichotomy m.length c.length with h' | h' | h'
      · exact .pair (.perm p) (q.grows t h')
      · exact .perm (p.comp (.step q h'))
      · rw [← Category.comp_id (_ ≫ _)]
        exact .short (h'.trans_eq p.length.symm) _ _
    | short z a b => rw [Category.assoc]; exact .short z _ _
    | @pair m n f g e a _ =>
      have shorter : m.length < d := by have := a.length; omega
      rw [Category.assoc]
      rcases a.slide q with ⟨r,b,v,c,hv,h⟩ | ⟨v,c,hv,h⟩
      · rw [h,Linear.comp_smul,← Category.assoc]
        exact .smul c (.pair (ih shorter e b) hv)
      · rw [h,Linear.comp_smul]
        exact .smul c (post_shuffle_bounded e hv d shorter ih)
    | zero => rw [zero_comp]; exact .zero
    | add _ _ i j => rw [Preadditive.add_comp]; exact .add (i lt q) (j lt q)
    | smul z _ i => rw [Linear.smul_comp]; exact .smul z (i lt q)

theorem post_circuit {f : w l ⟶ w m} {g : w m ⟶ w n} (h : Reduced f) (p : Circuit g) :
    Reduced (f ≫ g) := by
  induction p generalizing l with
  | step q => exact h.post_gate q
  | comp _ _ i j => rw [← Category.assoc]; exact j (i h)
  | zero => rw [comp_zero]; exact .zero
  | add _ _ i j => rw [Preadditive.comp_add]; exact .add (i h) (j h)
  | smul c _ i => rw [Linear.comp_smul]; exact .smul c (i h)

end Reduced

theorem Circuit.reduced {f : w l ⟶ w m} (h : Circuit f) : Reduced f := by
  rw [← Category.id_comp f]
  exact Reduced.post_circuit (.perm (.id _)) h

end CatLib.OrientedBrauer
