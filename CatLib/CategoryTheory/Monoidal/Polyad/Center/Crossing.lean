/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:28:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Words

/-! # Relations among successive homogeneous crossings -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
variable [RightRigidCategory C]

theorem seq_ext {f d : S.obj g X ⊗ A ⟶ A ⊗ Y}
    (e : ∀ ⦃B : C⦄ (b : S.P g B), seq (S.part X b) f = seq (S.part X b) d) : f = d := by
  apply S.tensor_ext
  intro B b
  apply (cancel_mono (α_ B A Y).inv).mp
  apply (cancel_epi (α_ X B A).inv).mp
  simp only [assoc]
  exact e b

theorem seq_cross (p : g * h = k) (X : C) (a : S.P h A) (b : S.P g B) :
    seq (S.part X a) (S.cross p X b) = S.part X (S.prod p a b) := by
  rw [seq,S.part_cross_assoc]
  simp

theorem cross_tensor (p : h * g = l) (q : k * h = m) (r : m * g = n) (s : k * l = n)
    (X : C) (b : S.P h B) (e : S.P k E) :
    S.cross r X (S.prod q b e) = seq (S.cross p X b) (S.cross s X e) := by
  apply S.seq_ext
  intro A a
  apply (cancel_epi (X ◁ (α_ A B E).hom)).mp
  rw [S.seq_cross,seq_assoc,S.seq_cross,S.seq_cross]
  exact S.natural X _ _ _

theorem cross_one (g : G) (X : C) : S.cross (one_mul g) X S.one = empty (S.obj g X) := by
  apply S.seq_ext
  intro A a
  apply (cancel_mono ((ρ_ A).hom ▷ S.obj g X)).mp
  rw [S.seq_cross,← S.natural X _ a]
  unfold seq empty
  rw [show X ◁ (ρ_ A).hom = (α_ X A _).inv ≫ (ρ_ (X ⊗ A)).hom by monoidal,
    assoc,← rightUnitor_naturality]
  monoidal

@[reassoc] theorem cross_map (p : g * h = k) (b : S.P g B) (f : X ⟶ Y) :
    (S.functor h).map f ▷ B ≫ S.cross p Y b = S.cross p X b ≫ B ◁ (S.functor k).map f := by
  apply S.seq_ext
  intro A a
  rw [seq_slide,S.map_part,← seq_pre,S.seq_cross,← seq_post,S.seq_cross,S.map_part]

def unit (X : C) : X ⟶ S.obj 1 X :=
  (ρ_ X).inv ≫ S.part X S.one ≫ (λ_ (S.obj 1 X)).hom

omit [RightRigidCategory C] in
@[reassoc] theorem part_one (X : C) :
    S.part X S.one = empty X ≫ (𝟙_ C) ◁ S.unit X := by
  rw [empty,assoc,← leftUnitor_inv_naturality,unit]
  simp

@[reassoc] theorem unit_cross (a : S.P g A) (X : C) :
    S.unit X ▷ A ≫ S.cross (mul_one g) X a = S.part X a := by
  have h := S.seq_cross (mul_one g) X S.one a
  rw [S.part_one,← seq_slide] at h
  have t := S.natural X (S.prod (mul_one g) S.one a) a (λ_ A).hom
  rw [← h] at t
  let f := S.unit X ▷ A ≫ S.cross (mul_one g) X a
  have e : X ◁ (λ_ A).hom ≫ f = seq (empty X) f ≫ (λ_ A).hom ▷ _ := by
    rw [seq,empty,assoc,assoc,assoc,assoc,← leftUnitor_tensor_hom,
      leftUnitor_naturality]
    monoidal
  exact (cancel_epi (X ◁ (λ_ A).hom)).mp (e.trans t.symm)

def mul (p : g * h = k) (X : C) : S.obj g (S.obj h X) ⟶ S.obj k X :=
  S.desc (fun _ b => S.cross p X b) (fun _ _ a b f => S.cross_nat p X a b f)

@[reassoc] theorem part_mul (p : g * h = k) (X : C) (a : S.P g A) :
    S.part (S.obj h X) a ≫ A ◁ S.mul p X = S.cross p X a := S.fac ..

@[reassoc] theorem mul_cross (p : h * g = l) (q : k * h = m) (r : m * g = n) (s : k * l = n)
    (X : C) (e : S.P k E) :
    S.mul p X ▷ E ≫ S.cross s X e = S.cross q (S.obj g X) e ≫ E ◁ S.mul r X := by
  apply S.seq_ext
  intro B b
  rw [seq_slide,S.part_mul,← seq_post,S.seq_cross,S.part_mul,S.cross_tensor p q r s]

end CatLib.GradedCentralizer
