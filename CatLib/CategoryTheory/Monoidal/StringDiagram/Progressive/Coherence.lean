/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:13:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Components
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Flattening boundaries and coherence of the framing maps -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}

namespace Boundary

def word : Boundary I → List I
  | empty => []
  | wire i => [i]
  | pair a b => a.word ++ b.word

def put : List I → Boundary I → Boundary I
  | [], x => x
  | i :: s, x => wire i ⋆ᵇ put s x

def flat (s : List I) : Boundary I := put s empty

@[simp] theorem word_put (s : List I) (x : Boundary I) : (put s x).word = s ++ x.word := by
  induction s <;> simp_all [put,word]

@[simp] theorem word_flat (s : List I) : (flat s).word = s := by simp [flat,word]

@[simp] theorem length_word (a : Boundary I) : a.word.length = a.width := by
  induction a <;> simp_all [word,width]

def run : Boundary I → Boundary I → Boundary I
  | empty, x => x
  | wire i, x => wire i ⋆ᵇ x
  | pair a b, x => a.run (b.run x)

theorem run_eq (a x : Boundary I) : a.run x = put a.word x := by
  have t (x : Boundary I) (s t : List I) : put (s ++ t) x = put s (put t x) := by
    induction s <;> simp_all [put]
  induction a generalizing x with
  | pair a b i j => rw [run,i,j,word,t]
  | _ => rfl

end Boundary
namespace Move
variable {a b : Boundary I}

theorem word (e : Move I a b) : a.word = b.word := by
  induction e <;> simp_all [Boundary.word]

def reduce : (a x : Boundary I) → Move I (a ⋆ᵇ x) (a.run x)
  | .empty, x => .left x
  | .wire _, _ => .refl _
  | .pair a b, x => .trans (.assoc a b x)
      (.trans (.pair (.refl a) (reduce b x)) (reduce a (b.run x)))

def flatten (a : Boundary I) : Move I a (flat a.word) :=
  (right a).symm.trans ((run_eq a empty) ▸ reduce a empty : Move I (a ⋆ᵇ empty) (put a.word empty))

def ofEq (h : a = b) : Move I a b := h ▸ refl a

def ofWord (h : a.word = b.word) : Move I a b :=
  (flatten a).trans ((ofEq (congrArg flat h)).trans (flatten b).symm)

variable {C : Type*} [Category* C] [MonoidalCategory C] (c : I → C)

theorem reduce_natural (e : Move I a b) (x : Boundary I) :
    ∃ h : a.run x = b.run x, ((reduce a x).iso c).hom ≫ eqToHom (congrArg (obj c) h) =
      (e.iso c).hom ▷ x.obj c ≫ ((reduce b x).iso c).hom := by
  induction e generalizing x with
  | refl => exact ⟨rfl,by simp [iso]⟩
  | trans e t he ht =>
    obtain ⟨h,H⟩ := he x
    obtain ⟨k,K⟩ := ht x
    refine ⟨h.trans k,?_⟩
    rw [← eqToHom_trans (congrArg (obj c) h) (congrArg (obj c) k),← Category.assoc,H,
      Category.assoc,K,iso,Iso.trans_hom,comp_whiskerRight,Category.assoc]
  | symm e he =>
    obtain ⟨h,H⟩ := he x
    refine ⟨h.symm,?_⟩
    simp only [iso,Iso.symm_hom]
    rw [← cancel_mono (eqToHom (congrArg (obj c) h)),Category.assoc,eqToHom_trans,
      eqToHom_refl,comp_id,Category.assoc, H,← Category.assoc,← comp_whiskerRight,
      Iso.inv_hom_id,id_whiskerRight]
    exact (id_comp _).symm
  | assoc => exact ⟨rfl,by simp only [reduce,iso,obj,Iso.trans_hom,tensorIso_hom,eqToHom_refl,comp_id,
      Iso.refl_hom,id_tensorHom]; monoidal⟩
  | left => exact ⟨rfl,by simp only [reduce,iso,obj,Iso.trans_hom,tensorIso_hom,eqToHom_refl,comp_id,
      Iso.refl_hom,id_tensorHom]; monoidal⟩
  | right => exact ⟨rfl,by simp only [reduce,iso,obj,Iso.trans_hom,tensorIso_hom,eqToHom_refl,comp_id,
      Iso.refl_hom,id_tensorHom]; monoidal⟩
  | @pair a b d f e t he ht =>
    obtain ⟨k,K⟩ := ht x
    obtain ⟨h,H⟩ := he (f.run x)
    refine ⟨(congrArg a.run k).trans h,?_⟩
    have R (y z : Boundary I) (p : y = z) :
        ((reduce a y).iso c).hom ≫ eqToHom (congrArg (obj c) (congrArg a.run p)) =
        a.obj c ◁ eqToHom (congrArg (obj c) p) ≫ ((reduce a z).iso c).hom := by
      subst z; simp
    simp only [reduce,iso,obj,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,id_tensorHom,
      Category.assoc]
    rw [← eqToHom_trans (congrArg (obj c) (congrArg a.run k)) (congrArg (obj c) h),
      ← Category.assoc _ (eqToHom _) _,R _ _ k,Category.assoc,H,← Category.assoc (a.obj c ◁ _),
      ← whiskerLeft_comp,K,whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc _ ((reduce f x).iso c).hom,tensorHom_def',comp_whiskerRight,
      Category.assoc,associator_naturality_left_assoc,associator_naturality_middle_assoc]
    rfl

theorem unique (e t : Move I a b) : (e.iso c).hom = (t.iso c).hom := by
  obtain ⟨h,H⟩ := reduce_natural c e empty
  obtain ⟨_,K⟩ := reduce_natural c t empty
  have q := (cancel_mono ((reduce b empty).iso c).hom).mp (H.symm.trans K)
  apply (cancel_epi (ρ_ (a.obj c)).hom).mp
  rw [← rightUnitor_naturality,← rightUnitor_naturality]
  exact congrArg (fun f => f ≫ (ρ_ _).hom) q

end Move
end CatLib.StringDiagram
