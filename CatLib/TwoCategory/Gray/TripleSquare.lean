/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:11:38 +08:00
-/
module

public import CatLib.TwoCategory.Gray.MapSquare
public import CatLib.TwoCategory.Gray.PartialTensor

/-! # Squares on three tensor factors

Restrict the associativity equality of pseudofunctors to a commuting square
in the triple product. The first and last components can be computed
independently before the last application of the tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.MonoidStructure
open CategoryTheory Bicategory Bicategory.Prod
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

/-- Tensor the first two objects of a triple. -/
abbrev firstTwo : (B × B) × B ⥤ᵖ B × B :=
  pair ((fst (B × B) B).toPseudofunctor.comp G.tensor) (snd (B × B) B).toPseudofunctor

/-- Project to the last two coordinates. -/
abbrev lastPair (B : Type*) [Bicategory B] : (B × B) × B ⥤ᵖ B × B :=
  pair ((fst (B × B) B).toPseudofunctor.comp (snd B B).toPseudofunctor)
    (snd (B × B) B).toPseudofunctor

/-- Tensor the last two objects of a triple. -/
abbrev lastTwo : (B × B) × B ⥤ᵖ B × B :=
  pair ((fst (B × B) B).toPseudofunctor.comp (fst B B).toPseudofunctor)
    ((lastPair B).comp G.tensor)

variable {a b c d : (B × B) × B} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {i : c ⟶ d}

theorem firstTwo_isIdentity (f : a ⟶ b) (g : b ⟶ d)
    (m : IsIdentity (G.tensor.mapComp (a := a.1) (b := b.1) (c := d.1) f.1 g.1)) :
    IsIdentity (G.firstTwo.mapComp f g) :=
  (comp_isIdentity (fst (B × B) B).toPseudofunctor G.tensor (f := f) (g := g)
    ⟨rfl,rfl⟩ m).prod ⟨rfl,rfl⟩

omit [Strict B] in
private theorem firstProj_isIdentity (f : a ⟶ b) (g : b ⟶ d) :
    IsIdentity (((fst (B × B) B).toPseudofunctor.comp
      (fst B B).toPseudofunctor).mapComp f g) :=
  comp_isIdentity _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

omit [Strict B] in
private theorem lastPair_isIdentity (f : a ⟶ b) (g : b ⟶ d) :
    IsIdentity ((lastPair B).mapComp f g) :=
  (comp_isIdentity (fst (B × B) B).toPseudofunctor (snd B B).toPseudofunctor
    (f := f) (g := g) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩).prod ⟨rfl,rfl⟩

theorem lastTwo_isIdentity (f : a ⟶ b) (g : b ⟶ d)
    (m : IsIdentity (G.tensor.mapComp ((lastPair B).map f) ((lastPair B).map g))) :
    IsIdentity (G.lastTwo.mapComp f g) :=
  (firstProj_isIdentity f g).prod (comp_isIdentity (lastPair B) G.tensor
    (lastPair_isIdentity f g) m)

/-- In the first parenthesization, the square is the product of the square
on the first two variables and an identity transport on the third. -/
theorem firstTwo_square (p : f ≫ g = h ≫ i) :
    mapSquare G.firstTwo p =
      mapSquare G.tensor (a := a.1) (b := b.1) (c := c.1) (d := d.1)
        (f := f.1) (g := g.1) (h := h.1) (i := i.1) (congrArg _root_.Prod.fst p) ×ₘ
      eqToHom (congrArg _root_.Prod.snd p) := by
  unfold firstTwo
  rw [mapSquare_pair]
  have m := mapSquare_comp_of_inner (fst (B × B) B).toPseudofunctor G.tensor p
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl (congrArg _root_.Prod.fst p)
  rw [eq_of_heq m]
  congr 1
  unfold mapSquare
  exact Category.id_comp _ |>.trans (Category.comp_id _)

/-- The corresponding calculation for the second parenthesization. -/
theorem lastTwo_square (p : f ≫ g = h ≫ i) :
    mapSquare G.lastTwo p =
      eqToHom (congrArg (fun z : a ⟶ d => z.1.1) p) ×ₘ
      mapSquare G.tensor (f := (lastPair B).map f) (g := (lastPair B).map g)
        (h := (lastPair B).map h) (i := (lastPair B).map i)
        (congrArg (lastPair B).map p) := by
  unfold lastTwo
  rw [mapSquare_pair]
  have m := mapSquare_comp_of_inner (lastPair B) G.tensor p
    (lastPair_isIdentity f g) (lastPair_isIdentity h i) rfl rfl rfl rfl (congrArg (lastPair B).map p)
  rw [eq_of_heq m]
  congr 1
  simp only [mapSquare, (firstProj_isIdentity f g).choose_spec,
    (firstProj_isIdentity h i).choose_spec, eqToIso.inv, eqToIso.hom, eqToHom_trans]

end CatLib.TwoCategory.Gray.MonoidStructure
