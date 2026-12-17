/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:30:52 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.MinimalRow

/-! # Detecting indecomposable summands by the symmetric group quotient

A nonzero idempotent symbol cannot come from a nilpotent endomorphism.
This allows changes of basis in the quotient to be realized on the
actual summands at all parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {V W : DeligneRep t} {X : Row t}

theorem iso_of_symbol (i : Indecomposable V)
    (a : (rows t).obj X ⟶ V) (b : V ⟶ (rows t).obj X)
    (idem : IsIdempotentElem (symbol X (a ≫ b))) (ne : symbol X (a ≫ b) ≠ 0) :
    IsIso (b ≫ a) := by
  let f := End.of (b ≫ a)
  rcases unit_or_nilpotent k i f with u | ⟨n,hn⟩
  · exact (isUnit_iff_isIso f).mp u
  have pow (m : ℕ) : symbol X (a ≫ (f^m).asHom ≫ b) = symbol X (a ≫ b) := by
    induction m with
    | zero => rw [pow_zero, End.one_asHom, Category.id_comp]
    | succ m ih =>
      rw [pow_succ, End.mul_asHom]
      change symbol X (a ≫ ((b ≫ a) ≫ (f^m).asHom) ≫ b) = _
      rw [Category.assoc (b ≫ a), Category.assoc b, ← Category.assoc a b, symbol_comp,
        ih, idem.eq]
  have e := pow n
  rw [hn, End.zero_asHom, zero_comp, comp_zero, map_zero] at e
  exact (ne e.symm).elim

/-- Normalize the splitting at an indecomposable without changing an
idempotent symbol. -/
theorem realize_symbol (i : Indecomposable V)
    (a : (rows t).obj X ⟶ V) (b : V ⟶ (rows t).obj X)
    (idem : IsIdempotentElem (symbol X (a ≫ b))) (ne : symbol X (a ≫ b) ≠ 0) :
    ∃ r : Retract V ((rows t).obj X), symbol X (r.r ≫ r.i) = symbol X (a ≫ b) := by
  have iso := iso_of_symbol i a b idem ne
  let g := inv (b ≫ a)
  let r : Retract V ((rows t).obj X) := retractOfComposite b a
  refine ⟨r,?_⟩
  let D := a ≫ g ≫ g ≫ b
  have e : (a ≫ b) ≫ D = r.r ≫ r.i := by
    change (a ≫ b) ≫ a ≫ g ≫ g ≫ b = (a ≫ g) ≫ b
    rw [Category.assoc, ← Category.assoc b, IsIso.hom_inv_id_assoc, Category.assoc]
  have h : (a ≫ b) ≫ r.r ≫ r.i = a ≫ b := by
    change (a ≫ b) ≫ (a ≫ g) ≫ b = a ≫ b
    rw [Category.assoc, Category.assoc a g, ← Category.assoc b, IsIso.hom_inv_id_assoc]
  calc
    _ = symbol X D * symbol X (a ≫ b) := by rw [← symbol_comp, e]
    _ = symbol X D * (symbol X (a ≫ b) * symbol X (a ≫ b)) := by rw [idem.eq]
    _ = _ := by rw [← mul_assoc, ← symbol_comp, e, ← symbol_comp, h]

theorem iso_of_equal_symbol (i : Indecomposable V) (j : Indecomposable W)
    (r : Retract V ((rows t).obj X)) (s : Retract W ((rows t).obj X))
    (e : symbol X (r.r ≫ r.i) = symbol X (s.r ≫ s.i))
    (ne : symbol X (r.r ≫ r.i) ≠ 0) : Nonempty (V ≅ W) := by
  have p : IsIdempotentElem (symbol X (r.r ≫ r.i)) := by
    change symbol X _ * symbol X _ = _
    rw [← symbol_comp, Category.assoc, r.retract_assoc]
  let f := r.i ≫ s.r
  let g := s.i ≫ r.r
  have q : symbol X ((r.r ≫ f) ≫ g ≫ r.i) = symbol X (r.r ≫ r.i) := by
    have u : (r.r ≫ f) ≫ g ≫ r.i = (r.r ≫ r.i) ≫ (s.r ≫ s.i) ≫ (r.r ≫ r.i) := by
      simp only [f,g,Category.assoc]
    rw [u,symbol_comp,symbol_comp,← e,p.eq,p.eq]
  have a := iso_of_symbol j (r.r ≫ f) (g ≫ r.i) (by rw [q]; exact p) (by rw [q]; exact ne)
  rw [Category.assoc, r.retract_assoc] at a
  have l : g ≫ f ≫ inv (g ≫ f) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  have nz : g ≠ 0 := fun z => j.1 ((IsZero.iff_id_eq_zero _).mpr
    (l.symm.trans ((congrArg (· ≫ f ≫ inv (g ≫ f)) z).trans zero_comp)))
  have := iso_of_left_inverse i g nz _ l
  exact ⟨(asIso g).symm⟩

end CatLib.PartitionDiagram
