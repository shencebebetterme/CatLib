/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:36:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Inverse

/-! # Actions and half-braidings on homogeneous objects -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
def beta (a : S.P g A) (u : S.obj g X ⟶ X) := S.part X a ≫ A ◁ u

@[reassoc] theorem beta_nat (a : S.P g A) (b : S.P g B) (u : S.obj g X ⟶ X) (f : A ⟶ B) :
    X ◁ f ≫ S.beta b u = S.beta a u ≫ f ▷ X := by
  rw [beta,beta,S.natural_assoc X a,assoc,whisker_exchange]

theorem action_map (u : S.obj g X ⟶ X) (v : S.obj g Y ⟶ Y) (f : X ⟶ Y) :
    (S.functor g).map f ≫ v = u ≫ f ↔
      ∀ ⦃A : C⦄ (a : S.P g A), f ▷ A ≫ S.beta a v = S.beta a u ≫ A ◁ f := by
  have e (A : C) (a : S.P g A) :
      S.part X a ≫ A ◁ ((S.functor g).map f ≫ v) = f ▷ A ≫ S.beta a v := by
    rw [whiskerLeft_comp,S.map_part_assoc,assoc,beta]
  constructor
  · intro h A a
    rw [← e,h,beta,whiskerLeft_comp,assoc]
  · intro h
    apply S.ext
    intro A a
    rw [e,h,beta,assoc,whiskerLeft_comp]

theorem beta_tensor (u : S.obj g X ⟶ X) (v : S.obj g Y ⟶ Y) (a : S.P g A) :
    S.beta a (S.split g X Y ≫ (u ⊗ₘ v)) = stack (S.beta a u) (S.beta a v) := by
  rw [beta,whiskerLeft_comp,S.part_split_assoc,stack_post]
  rfl

theorem beta_one (u : S.obj 1 X ⟶ X) :
    S.beta S.one u = empty X ≫ (𝟙_ C) ◁ (S.unit X ≫ u) := by
  rw [beta,S.part_one,assoc,whiskerLeft_comp]

variable [RightRigidCategory C]

theorem action_mul (p : g * h = k) (u : S.obj g X ⟶ X) (v : S.obj h X ⟶ X) (w : S.obj k X ⟶ X) :
    (S.functor g).map v ≫ u = S.mul p X ≫ w ↔
      ∀ ⦃A B : C⦄ (a : S.P h A) (b : S.P g B),
        S.beta (S.prod p a b) w = seq (S.beta a v) (S.beta b u) := by
  have e (A B : C) (a : S.P h A) (b : S.P g B) :
      seq (S.part X a) (S.part (S.obj h X) b ≫ B ◁ ((S.functor g).map v ≫ u)) =
        seq (S.beta a v) (S.beta b u) := by
    rw [whiskerLeft_comp,S.map_part_assoc,assoc,seq_slide]
    rfl
  have d (A B : C) (a : S.P h A) (b : S.P g B) :
      seq (S.part X a) (S.part (S.obj h X) b ≫ B ◁ (S.mul p X ≫ w)) =
        S.beta (S.prod p a b) w := by
    rw [whiskerLeft_comp,S.part_mul_assoc,← seq_post,S.seq_cross,beta]
  constructor
  · intro r A B a b
    rw [← e,← d,r]
  · intro r
    apply S.ext
    intro B b
    apply S.seq_ext
    intro A a
    rw [e,d,r]

theorem unit_of_mul (u : S.obj 1 X ⟶ X)
    (e : (S.functor 1).map u ≫ u = S.mul (one_mul 1) X ≫ u)
    (h : IsIso (S.beta S.one u)) : S.unit X ≫ u = 𝟙 _ := by
  have iso : IsIso (S.unit X ≫ u) := by
    rw [unit,assoc,assoc,← leftUnitor_naturality,← assoc (S.part X S.one)]
    change IsIso ((ρ_ X).inv ≫ S.beta S.one u ≫ _)
    infer_instance
  have n : u ≫ S.unit X = S.unit (S.obj 1 X) ≫ (S.functor 1).map u :=
    S.insertion.naturality u
  apply (cancel_epi (S.unit X ≫ u)).mp
  rw [comp_id,assoc,← assoc u,n,assoc,e,← assoc (S.unit (S.obj 1 X)),S.left,id_comp]

variable [LeftRigidCategory C] [S.DualClosed]

theorem beta_iso (u : ∀ g, S.obj g X ⟶ X)
    (e : S.unit X ≫ u 1 = 𝟙 X)
    (d : ∀ ⦃g h k : G⦄ (p : g * h = k), (S.functor g).map (u h) ≫ u g = S.mul p X ≫ u k)
    (a : S.P g A) : IsIso (S.beta a (u g)) := by
  have o : S.beta S.one (u 1) = empty X := by rw [S.beta_one,e,whiskerLeft_id,comp_id]
  have b := DualClosed.left (S := S) a
  apply iso_of_dual _ (S.beta b (u g⁻¹))
  · rw [← (S.action_mul _ _ _ _).mp (d (inv_mul_cancel g)) a b,← S.beta_nat _ S.one,o]
  · rw [← (S.action_mul _ _ _ _).mp (d (mul_inv_cancel g)) b a,S.beta_nat S.one,o]

end CatLib.GradedCentralizer
