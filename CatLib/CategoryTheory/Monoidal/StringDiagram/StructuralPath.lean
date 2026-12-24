/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:10:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Coherence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Structural paths for a braided tensor product

Mac Lane, *Natural associativity and commutativity* (1963), §§4–5.
A path records applications of the structural isomorphisms inside arbitrary
bracketed words, in either direction. The right unitor is derived.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory BraidedCategory Boundary
set_option backward.isDefEq.respectTransparency false

universe u
variable {I : Type u} {J : Type*}

/-- Mac Lane's expanded instances and their composites. -/
inductive StructuralPath (I : Type u) : Boundary I → Boundary I → Type u
  | refl (a) : StructuralPath I a a
  | assoc (x y z) : StructuralPath I ((x ⋆ᵇ y) ⋆ᵇ z) (x ⋆ᵇ y ⋆ᵇ z)
  | left (x) : StructuralPath I (.empty ⋆ᵇ x) x
  | swap (x y) : StructuralPath I (x ⋆ᵇ y) (y ⋆ᵇ x)
  | symm {a b} : StructuralPath I a b → StructuralPath I b a
  | trans {a b d} : StructuralPath I a b → StructuralPath I b d → StructuralPath I a d
  | pair {a b d e} : StructuralPath I a b → StructuralPath I d e →
      StructuralPath I (a ⋆ᵇ d) (b ⋆ᵇ e)

/-- Substitute arbitrary words into the letters. -/
def Boundary.subst (s : I → Boundary J) : Boundary I → Boundary J
  | .empty => .empty
  | .wire i => s i
  | .pair a b => a.subst s ⋆ᵇ b.subst s

namespace StructuralPath
variable {a b : Boundary I}

/-- Equation (5.4), with the unit moved across before contracting. -/
def right (x : Boundary I) : StructuralPath I (x ⋆ᵇ .empty) x :=
  (swap x .empty).trans (left x)

theorem perm (p : StructuralPath I a b) : a.word.Perm b.word := by
  induction p with
  | refl => exact .refl _
  | assoc => simp [word]
  | left => simp [word]
  | swap => exact List.perm_append_comm
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | pair _ _ h k => exact h.append k

/-- A word substitution acts on every intermediate expression of a path. -/
def subst (s : I → Boundary J) :
    {a b : Boundary I} → StructuralPath I a b → StructuralPath J (a.subst s) (b.subst s)
  | _, _, .refl _ => .refl _
  | _, _, .assoc _ _ _ => .assoc _ _ _
  | _, _, .left _ => .left _
  | _, _, .swap _ _ => .swap _ _
  | _, _, .symm p => .symm (subst s p)
  | _, _, .trans p q => .trans (subst s p) (subst s q)
  | _, _, .pair p q => .pair (subst s p) (subst s q)

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (c : I → C)

/-- Interpret every structural path in a braided category. The equality
theorem for parallel paths will use symmetry. -/
def iso : {a b : Boundary I} → StructuralPath I a b → (a.obj c ≅ b.obj c)
  | _, _, .refl _ => Iso.refl _
  | _, _, .assoc _ _ _ => α_ _ _ _
  | _, _, .left _ => λ_ _
  | _, _, .swap _ _ => β_ _ _
  | _, _, .symm p => (iso p).symm
  | _, _, .trans p q => iso p ≪≫ iso q
  | _, _, .pair p q => iso p ⊗ᵢ iso q

theorem iso_right (x : Boundary I) : ((right x).iso c).hom = (ρ_ (x.obj c)).hom :=
  braiding_leftUnitor _

end StructuralPath

namespace Boundary
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (c : I → C) (d : J → C) (s : I → Boundary J)
  (e : ∀ i, c i ≅ (s i).obj d)

/-- Assemble the comparison isomorphisms on the substituted letters. -/
def substIso : (a : Boundary I) → a.obj c ≅ (a.subst s).obj d
  | .empty => Iso.refl _
  | .wire i => e i
  | .pair a b => substIso a ⊗ᵢ substIso b

end Boundary

namespace StructuralPath
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (c : I → C) (d : J → C) (s : I → Boundary J)
  (e : ∀ i, c i ≅ (s i).obj d) {a b : Boundary I}

/-- Naturality of structural paths under substitution of isomorphic words. -/
@[reassoc] theorem subst_natural (p : StructuralPath I a b) :
    (p.iso c).hom ≫ (b.substIso c d s e).hom =
      (a.substIso c d s e).hom ≫ ((p.subst s).iso d).hom := by
  induction p with
  | refl => simp [iso, subst]
  | assoc => exact (associator_naturality _ _ _).symm
  | left =>
    simp only [subst, iso, substIso, tensorIso_hom, Iso.refl_hom, id_tensorHom]
    exact (leftUnitor_naturality _).symm
  | swap => exact (braiding_naturality _ _).symm
  | symm p ih =>
    rw [subst, iso, iso, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, ih,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | trans p q ih jh =>
    simp only [iso, subst, Iso.trans_hom, Category.assoc, jh]
    rw [← Category.assoc, ih, Category.assoc]
  | pair p q ih jh =>
    simp only [iso, subst, substIso, tensorIso_hom, tensorHom_comp_tensorHom, ih, jh]

include e in
theorem equal_of_subst (p q : StructuralPath I a b)
    (h : ((p.subst s).iso d).hom = ((q.subst s).iso d).hom) :
    (p.iso c).hom = (q.iso c).hom := by
  apply (cancel_mono (b.substIso c d s e).hom).mp
  rw [p.subst_natural c d s e, q.subst_natural c d s e, h]

end StructuralPath

namespace StructuralPath
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (c : I → C) {a b : Boundary I}

/-- When there are no wires on the left, a crossing is a rebracketing. -/
private theorem swap_left_empty (h : a.word = []) (b : Boundary I) :
    ∃ t : Move I (a ⋆ᵇ b) (b ⋆ᵇ a), (t.iso c).hom = ((swap a b).iso c).hom := by
  let w : Move I a .empty := Move.ofWord h
  refine ⟨(w.pair (.refl b)).trans ((Move.left b).trans
    ((Move.right b).symm.trans (.pair (.refl b) w.symm))), ?_⟩
  simp only [Move.iso, iso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  apply (cancel_mono (b.obj c ◁ (w.iso c).hom)).mp
  erw [Category.assoc, Category.assoc, Category.assoc, whiskerLeft_inv_hom, Category.comp_id,
    ← braiding_naturality_left]
  apply (cancel_mono (ρ_ (b.obj c)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, obj, braiding_rightUnitor]

private theorem swap_right_empty (a : Boundary I) (h : b.word = []) :
    ∃ t : Move I (a ⋆ᵇ b) (b ⋆ᵇ a), (t.iso c).hom = ((swap a b).iso c).hom := by
  let w : Move I b .empty := Move.ofWord h
  refine ⟨((Move.refl a).pair w).trans ((Move.right a).trans
    ((Move.left a).symm.trans (w.symm.pair (.refl a)))), ?_⟩
  simp only [Move.iso, iso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  apply (cancel_mono ((w.iso c).hom ▷ a.obj c)).mp
  erw [Category.assoc, Category.assoc, Category.assoc, inv_hom_whiskerRight, Category.comp_id,
    ← braiding_naturality_right]
  apply (cancel_mono (λ_ (a.obj c)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, obj, braiding_leftUnitor]

/-- With at most one wire, every crossing has an empty side. The whole
path can be replaced by a path of associators and unitors. -/
theorem toMove (p : StructuralPath I a b) (h : a.word.length ≤ 1) :
    ∃ t : Move I a b, (t.iso c).hom = (p.iso c).hom := by
  induction p with
  | refl => exact ⟨.refl _, rfl⟩
  | assoc => exact ⟨.assoc _ _ _, rfl⟩
  | left => exact ⟨.left _, rfl⟩
  | swap x y =>
    rw [word, List.length_append] at h
    by_cases hx : x.word = []
    · exact swap_left_empty c hx y
    · have : x.word.length ≠ 0 := fun H => hx (List.length_eq_zero_iff.mp H)
      exact swap_right_empty c x (List.length_eq_zero_iff.mp (by omega))
  | symm p ih =>
    obtain ⟨t, ht⟩ := ih (p.perm.length_eq.le.trans h)
    exact ⟨t.symm, congrArg (fun e => e.inv) (Iso.ext ht)⟩
  | trans p q ih jh =>
    obtain ⟨t, ht⟩ := ih h
    obtain ⟨u, hu⟩ := jh (p.perm.length_eq.ge.trans h)
    exact ⟨t.trans u, by simp only [Move.iso, iso, Iso.trans_hom, ht, hu]⟩
  | pair p q ih jh =>
    rw [word, List.length_append] at h
    obtain ⟨t, ht⟩ := ih (by omega)
    obtain ⟨u, hu⟩ := jh (by omega)
    exact ⟨t.pair u, by simp only [Move.iso, iso, tensorIso_hom, ht, hu]⟩

theorem one_wire (p q : StructuralPath I a b) (h : a.word.length ≤ 1) :
    (p.iso c).hom = (q.iso c).hom := by
  obtain ⟨t, ht⟩ := p.toMove c h
  obtain ⟨u, hu⟩ := q.toMove c h
  exact ht.symm.trans ((Move.unique c t u).trans hu)

end StructuralPath
end CatLib.StringDiagram
