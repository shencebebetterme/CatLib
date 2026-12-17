/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:57:54 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.YoungGram

/-! # The leading term of a Young summand

A nonzero map from an indecomposable to another summand of its
minimal row splits in the stable range. Its symbol cannot vanish.
This identifies the multiplicity of each top label with the dimension
of the corresponding corner in the symmetric group algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] [CharZero k] {t : k} {r : ℕ}
    {V W : DeligneRep t} {p q : Nat.Partition r}
local notation "X" => standard t r

theorem Stable.symbol_faithful (h : Stable t r) (i : Indecomposable V)
    (a : Retract V ((rows t).obj (X))) (b : Retract W ((rows t).obj (X)))
    (ne : symbol (X) (a.r ≫ a.i) ≠ 0) (f : V ⟶ W)
    (z : symbol (X) (a.r ≫ f ≫ b.i) = 0) : f = 0 := by
  by_contra nz
  obtain ⟨U,j,s,u⟩ := nonzero_on_target k f nz
  have v : InRows r V := ⟨_,(card_standard t r).le,⟨a⟩⟩
  have w : InRows r U := ⟨_,(card_standard t r).le,⟨s.trans b⟩⟩
  have := h.iso v w i j _ u
  let g := s.r ≫ inv (f ≫ s.r)
  have e : f ≫ g = 𝟙 V := by rw [show g = _ from rfl, ← Category.assoc, IsIso.hom_inv_id]
  have l : (a.r ≫ f ≫ b.i) ≫ b.r ≫ g ≫ a.i = a.r ≫ a.i := by
    rw [Category.assoc,Category.assoc,b.retract_assoc,← Category.assoc f,e,Category.id_comp]
  exact ne (by rw [← l,symbol_comp,z,mul_zero])

/-- Orthogonality on the top row and multiplicity one, also when
the target cut contains additional summands on shorter rows. -/
theorem pairing_corner (h : Stable t r) (i : Indecomposable V)
    (a : Retract V ((rows t).obj (X))) (b : Retract W ((rows t).obj (X)))
    (ha : symbol (X) (a.r ≫ a.i) = Specht.projector k p)
    (hb : symbol (X) (b.r ≫ b.i) = Specht.projector k q) :
    pairing V W = if p = q then 1 else 0 := by
  have inj := h.symbol_faithful i a b (by rw [ha]; exact Specht.projector_ne_zero k p)
  let S : ((rows t).obj (X) ⟶ (rows t).obj (X)) →ₗ[k] MonoidAlgebra k (Equiv.Perm (Fin r)) :=
    symbol (X)
  have cut (f : V ⟶ W) :
      Specht.projector k q * S (a.r ≫ f ≫ b.i) * Specht.projector k p =
        symbol (X) (a.r ≫ f ≫ b.i) := by
    unfold S
    erw [← ha,← hb,← symbol_comp,← symbol_comp]
    simp only [Category.assoc, a.retract_assoc,b.retract_assoc]
  split
  next eq =>
    subst q
    let u := a.i ≫ b.r
    have eu : symbol (X) (a.r ≫ u ≫ b.i) = Specht.projector k p := by
      unfold u
      rw [Category.assoc,← Category.assoc a.r,symbol_comp,ha,hb,Specht.projector_idem]
    have nz : u ≠ 0 := fun z => Specht.projector_ne_zero k p
      (by rw [← eu,z,zero_comp,comp_zero,map_zero])
    suffices Module.finrank k (V ⟶ W) = 1 by rw [pairing,this,Nat.cast_one]
    apply (finrank_eq_one_iff_of_nonzero' u nz).mpr
    intro f
    obtain ⟨c,hc⟩ := Specht.projector_corner k p (symbol (X) (a.r ≫ f ≫ b.i))
    erw [cut] at hc
    refine ⟨c,sub_eq_zero.mp (inj _ ?_)⟩
    rw [Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,
      map_sub,map_smul,eu,hc,sub_self]
  next ne =>
    apply pairing_zero
    intro f
    exact inj _ ((cut f).symm.trans (Specht.orthogonal k (Ne.symm ne) _))

theorem pairing_leading (h : Stable t r) (p q : Nat.Partition r) :
    pairing (labeled t p) (piece t q) = if p = q then 1 else 0 := by
  obtain ⟨a,ha⟩ := labeled_shape t p
  apply pairing_corner h (labeled_indecomposable t p) a (pieceRetract t q) ha
  rw [piece_projector,symbol_permMap]

theorem pairing_self (h : Stable t r) (p : Nat.Partition r) :
    pairing (labeled t p) (labeled t p) = 1 := by
  obtain ⟨a,ha⟩ := labeled_shape t p
  rw [pairing_corner h (labeled_indecomposable t p) a a ha ha, ite_eq_left rfl]

end CatLib.PartitionDiagram
