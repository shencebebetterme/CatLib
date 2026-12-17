/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:21:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.WeakYangBaxter

/-! # Conjugation of adjacent operators on a tensor cube -/

@[expose] public section
namespace CatLib.YangBaxter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
variable {A : C}
open StringDiagram StringDiagram.Boundary StringDiagram.Diagram

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]

def cube (f : Triple A) : Triple (F.obj A) :=
  μ F A A ▷ F.obj A ≫ μ F (A ⊗ A) A ≫ F.map f ≫
    δ F (A ⊗ A) A ≫ δ F A A ▷ F.obj A

private abbrev oneWire : Boundary Unit := wire ()
private abbrev twoWires := oneWire ⋆ᵇ oneWire
private abbrev three := twoWires ⋆ᵇ oneWire

variable (f g : Operator A)
section
variable [IsFrobeniusMonoidal F]

theorem left_right :
    left (image F f) ≫ right (image F g) = cube F (left f ≫ right g) := by
  let t := box twoWires twoWires
  let s := reframe (.refl three) (Move.assoc oneWire oneWire oneWire).symm (forward t t)
  have h : s.Tree := Glued.reframe _ _ (Glued.forward ⟨(),rfl⟩ (.box ..) (.box ..))
  have u := h.preserved (fun _ => A) F (show s.Label (fun _ => A) from (f,g))
  simp only [s,t,oneWire,twoWires,three,value,transport,Move.iso,conjugate,obj,join,Boundary.split,
    Function.comp_apply,Iso.refl_hom,Iso.symm_hom,tensorHom_id,id_whiskerRight,Category.id_comp,
    Category.comp_id,Category.assoc] at u
  simpa only [left,right,image,cube,Category.assoc] using u

theorem right_left :
    right (image F f) ≫ left (image F g) = cube F (right f ≫ left g) := by
  let t := box twoWires twoWires
  let s := reframe (Move.assoc oneWire oneWire oneWire) (.refl three) (backward t t)
  have h : s.Tree := Glued.reframe _ _ (Glued.backward ⟨(),rfl⟩ (.box ..) (.box ..))
  have u := h.preserved (fun _ => A) F (show s.Label (fun _ => A) from (f,g))
  simp only [s,t,oneWire,twoWires,three,value,transport,Move.iso,conjugate,obj,join,Boundary.split,
    Function.comp_apply,Iso.refl_hom,tensorHom_id,id_whiskerRight,Category.id_comp,
    Category.comp_id,Category.assoc] at u
  simpa only [left,right,image,cube,Category.assoc] using u

theorem adjacent {f g : Operator A} (h : Adjacent f g) :
    Adjacent (image F f) (image F g) := by
  rw [Adjacent,left_right,right_left,h]

end

variable [IsSeparableFrobenius F]

theorem cube_left (p : Triple A) :
    cube F p ≫ left (image F f) = cube F (p ≫ left f) := by
  let s := after (.right .hole oneWire) (box three three) (box twoWires twoWires)
  have h : s.Connected := Glued.after (.pair (.wire ()) (.wire ())) (.box ..) (.box ..)
  have u := h.preserved (fun _ => A) F (show s.Label (fun _ => A) from (p,f))
  simp only [s,oneWire,twoWires,three,value,transport,Frame.plug,Frame.place,conjugate,obj,join,
    Boundary.split,Function.comp_apply,tensorHom_id,id_whiskerRight,Category.id_comp,
    Category.comp_id,Category.assoc] at u
  simpa only [left,image,cube,Category.assoc] using u

theorem cube_right (p : Triple A) :
    cube F p ≫ right (image F f) = cube F (p ≫ right f) := by
  let a := Move.assoc oneWire oneWire oneWire
  let t := reframe (.refl three) a (box three three)
  let s := reframe (.refl three) a.symm (after (.left oneWire .hole) t (box twoWires twoWires))
  have h : s.Connected := Glued.reframe _ _
    (.after (.pair (.wire ()) (.wire ())) (.reframe _ _ (.box ..)) (.box ..))
  have u := h.preserved (fun _ => A) F (show s.Label (fun _ => A) from (p,f))
  simp only [s,t,a,oneWire,twoWires,three,value,transport,Frame.plug,Frame.place,Move.iso,conjugate,
    obj,join,Boundary.split,Function.comp_apply,Iso.refl_hom,Iso.symm_hom,tensorHom_id,
    id_whiskerRight,Category.id_comp,Category.comp_id,Category.assoc] at u
  simpa only [right,image,cube,Category.assoc] using u

theorem lax {f : Operator A} (h : Lax f) : Lax (image F f) := by
  unfold Lax
  conv_lhs => rw [← Category.assoc, left_right, cube_left, Category.assoc]
  conv_rhs => rw [← Category.assoc, right_left, cube_right, Category.assoc]
  rw [h]

theorem weak {e f g : Operator A} (h : Weak e f g) :
    Weak (image F e) (image F f) (image F g) where
  idem := by rw [← image_comp,h.idem]
  lax := lax F h.lax
  inverse_lax := lax F h.inverse_lax
  ef := by rw [← image_comp,h.ef]
  fe := by rw [← image_comp,h.fe]
  eg := by rw [← image_comp,h.eg]
  ge := by rw [← image_comp,h.ge]
  fg := by rw [← image_comp,h.fg]
  gf := by rw [← image_comp,h.gf]
  ee_adj := adjacent F h.ee_adj
  ef_adj := adjacent F h.ef_adj
  fe_adj := adjacent F h.fe_adj

theorem weak_of_iso {f : Operator A} [IsIso f] (h : Lax f) :
    Weak (image F (𝟙 (A ⊗ A))) (image F f) (image F (inv f)) :=
  weak F (of_iso f h)

/-- A word starting on opposite pairs and continuing on arbitrary pairs. -/
def extend (u : Triple A) : List (Bool × Operator A) → Triple A
  | [] => u
  | (true,p) :: xs => extend (u ≫ left p) xs
  | (false,p) :: xs => extend (u ≫ right p) xs

theorem extend_image (xs : List (Bool × Operator A)) (u : Triple A) :
    extend (cube F u) (xs.map (Prod.map id (image F))) = cube F (extend u xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨_ | _,p⟩ := a <;>
      simp only [List.map_cons,Prod.map,id_eq,extend,cube_left,cube_right,ih]

/-- Corollary 3.2. The two suffixes may have different lengths. -/
theorem word_eq (p q : Operator A) (xs ys : List (Bool × Operator A))
    (h : extend (left f ≫ right g) xs = extend (right p ≫ left q) ys) :
    extend (left (image F f) ≫ right (image F g)) (xs.map (Prod.map id (image F))) =
    extend (right (image F p) ≫ left (image F q)) (ys.map (Prod.map id (image F))) := by
  rw [left_right,right_left,extend_image,extend_image,h]

end CatLib.YangBaxter
