/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:47:24 +08:00
-/
module

public import Mathlib.Data.Sym.NatCard

/-! # Fibers of a map on unordered pairs

For a repeated target label the two preimages are unordered. Distinct
target labels instead distinguish their two preimages, giving a product.
-/

@[expose] public section
noncomputable section
namespace CatLib
variable {X Y : Type*} (f : X → Y)

/-- The inverse image of a diagonal pair is the symmetric square of one fiber. -/
def diagonalPairFiber (a : Y) :
    Sym2 {x // f x = a} ≃ {p : Sym2 X // p.map f = s(a,a)} := by
  let g (q : Sym2 {x // f x = a}) : {p : Sym2 X // p.map f = s(a,a)} :=
    ⟨q.map Subtype.val,by
      induction q using Sym2.inductionOn with
      | _ x y => rw [Sym2.map_mk,Sym2.map_mk,x.property,y.property]⟩
  refine Equiv.ofBijective g ⟨fun _ _ h =>
    Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h),?_⟩
  rintro ⟨p,h⟩
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.map_mk,Sym2.eq_iff,or_self] at h
    exact ⟨s(⟨x,h.1⟩,⟨y,h.2⟩),Subtype.ext rfl⟩

/-- Distinct labels give an ordered choice of one lift for each. -/
def distinctPairFiber {a b : Y} (ne : a ≠ b) :
    {x // f x = a} × {x // f x = b} ≃ {p : Sym2 X // p.map f = s(a,b)} := by
  let g (q : {x // f x = a} × {x // f x = b}) : {p : Sym2 X // p.map f = s(a,b)} :=
    ⟨s(q.1.val,q.2.val),by rw [Sym2.map_mk,q.1.property,q.2.property]⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro p q h
    have e : s(p.1.val,p.2.val) = s(q.1.val,q.2.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,_⟩
    · exact Prod.ext (Subtype.ext u) (Subtype.ext v)
    · exact (ne (p.1.property.symm.trans ((congrArg f u).trans q.2.property))).elim
  · rintro ⟨p,h⟩
    induction p using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.map_mk,Sym2.eq_iff] at h
      rcases h with ⟨u,v⟩|⟨u,v⟩
      · exact ⟨(⟨x,u⟩,⟨y,v⟩),Subtype.ext rfl⟩
      · exact ⟨(⟨y,v⟩,⟨x,u⟩),Subtype.ext Sym2.eq_swap⟩

theorem card_unordered_pair_fiber [DecidableEq Y] {n : ℕ} (h : ∀ a, Nat.card {x // f x = a} = n)
    (p : Sym2 Y) : Nat.card {q : Sym2 X // q.map f = p} =
      if p.IsDiag then (n + 1).choose 2 else n * n := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    simp only [Sym2.mk_isDiag_iff]
    split
    · subst b
      rw [Nat.card_congr (diagonalPairFiber f a).symm,Sym2.natCard,h]
    · rw [Nat.card_congr (distinctPairFiber f ‹a ≠ b›).symm,Nat.card_prod,h,h]

end CatLib
