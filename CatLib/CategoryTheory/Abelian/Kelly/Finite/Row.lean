/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:15:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.FiniteImage


/-! # Testing coherence by projecting relations onto one coordinate

For a row of three maps with common codomain, suppose that only objects
Z with finite Hom(P,Z) can support a nonzero middle component of a
relation. In a coherent category all such components at P then lie in
a single finitely generated submodule of Hom(P,B).
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
open Sketch
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]

namespace Row
variable (k) {A B C D : X} (f : A ⟶ D) (g : B ⟶ D) (h : C ⟶ D)
local notation "Y" => represent k X

def map : ((Y).obj A ⊞ (Y).obj B) ⊞ (Y).obj C ⟶ (Y).obj D :=
  biprod.desc (biprod.desc ((Y).map f) ((Y).map g)) ((Y).map h)

def project : kernel (map k f g h) ⟶ (Y).obj B :=
  kernel.ι _ ≫ biprod.fst ≫ biprod.snd

variable {Z : X}

def triple (a : Z ⟶ A) (b : Z ⟶ B) (c : Z ⟶ C) :
    (Y).obj Z ⟶ ((Y).obj A ⊞ (Y).obj B) ⊞ (Y).obj C :=
  biprod.lift (biprod.lift ((Y).map a) ((Y).map b)) ((Y).map c)

theorem triple_map (a : Z ⟶ A) (b : Z ⟶ B) (c : Z ⟶ C) :
    triple k a b c ≫ map k f g h = (Y).map (a ≫ f + b ≫ g + c ≫ h) := by
  rw [triple,map,biprod.lift_desc,biprod.lift_desc]
  simp only [Functor.map_add,Functor.map_comp]

theorem factors (a : Z ⟶ A) (b : Z ⟶ B) (c : Z ⟶ C)
    (eq : a ≫ f + b ≫ g + c ≫ h = 0) :
    ∃ p : (Y).obj Z ⟶ kernel (map k f g h), p ≫ project k f g h = (Y).map b := by
  refine ⟨kernel.lift _ (triple k a b c) (by rw [triple_map,eq,Functor.map_zero]),?_⟩
  rw [project,kernel.lift_ι_assoc,triple,biprod.lift_fst_assoc,biprod.lift_snd]

theorem projected_zero
    (u : ∀ (a : Z ⟶ A) (b : Z ⟶ B) (c : Z ⟶ C), a ≫ f + b ≫ g + c ≫ h = 0 → b = 0)
    (p : (Y).obj Z ⟶ kernel (map k f g h)) : p ≫ project k f g h = 0 := by
  let t := p ≫ kernel.ι (map k f g h)
  obtain ⟨a,ha⟩ := (Y).map_surjective (t ≫ biprod.fst ≫ biprod.fst)
  obtain ⟨b,hb⟩ := (Y).map_surjective (t ≫ biprod.fst ≫ biprod.snd)
  obtain ⟨c,hc⟩ := (Y).map_surjective (t ≫ biprod.snd)
  have he : triple k a b c = t := by
    apply biprod.hom_ext
    · apply biprod.hom_ext <;> simp only [triple,biprod.lift_fst,biprod.lift_snd,ha,hb,assoc]
    · rw [triple,biprod.lift_snd,hc]
  have eq : a ≫ f + b ≫ g + c ≫ h = 0 := by
    apply (Y).map_injective
    rw [← triple_map,he,Functor.map_zero]
    simp only [t,assoc,kernel.condition,comp_zero]
  change p ≫ kernel.ι _ ≫ _ = _
  rw [← assoc,← hb,u a b c eq,Functor.map_zero]

theorem bounded (P : X)
    (u : ∀ Z : X, Module.Finite k (P ⟶ Z) ∨
      ∀ (a : Z ⟶ A) (b : Z ⟶ B) (c : Z ⟶ C), a ≫ f + b ≫ g + c ≫ h = 0 → b = 0)
    (gen : FG (kernel (map k f g h))) :
    ∃ W : Submodule k (P ⟶ B), W.FG ∧
      ∀ (a : P ⟶ A) (b : P ⟶ B) (c : P ⟶ C), a ≫ f + b ≫ g + c ≫ h = 0 → b ∈ W := by
  have ht : BoundedImage P (project k f g h) := by
    apply boundedImage_fg _ _ gen
    intro Z p
    rcases u Z with m|v
    · have : Module.Finite k ((Y).obj P ⟶ (Y).obj Z) :=
        Module.Finite.of_surjective ((Y).mapLinearMap k) (Y).map_surjective
      exact boundedImage_finite _ _
    · exact boundedImage_zero _ _ (projected_zero k f g h v p)
  obtain ⟨L,hl,t⟩ := ht
  let e : (P ⟶ B) ≃ₗ[k] ((Y).obj P ⟶ (Y).obj B) :=
    LinearEquiv.ofBijective ((Y).mapLinearMap k) ⟨(Y).map_injective,(Y).map_surjective⟩
  refine ⟨_,hl.map e.symm.toLinearMap,fun a b c he => ?_⟩
  obtain ⟨p,hp⟩ := factors k f g h a b c he
  exact ⟨_,t p,by rw [hp]; exact e.symm_apply_apply b⟩

theorem generated (coh : Coherent k X) : FG (kernel (map k f g h)) :=
  coh (.two (.two (.single A) (.single B)) (.single C)) (.single D) (map k f g h)

end Row

end CatLib.Kelly.Finite
