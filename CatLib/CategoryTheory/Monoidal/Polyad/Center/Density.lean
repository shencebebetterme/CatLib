/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:38:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Actions
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # Extension of half-braidings from homogeneous summands -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
variable [Preadditive C] [MonoidalPreadditive C]

/-- Each object is a finite sum of homogeneous objects. Only the
resolution of its identity is needed, so retracts are allowed. -/
class Decomposes (S : GradedCentralizer G C) : Prop where
  orthogonal {g h : G} {X Y : C} : S.P g X → S.P h Y → g ≠ h → ∀ f : X ⟶ Y, f = 0
  pieces (X : C) : ∃ (n : ℕ) (A : Fin n → C) (g : Fin n → G)
      (_ : ∀ i, S.P (g i) (A i)) (r : ∀ i, X ⟶ A i) (s : ∀ i, A i ⟶ X),
      ∑ i, r i ≫ s i = 𝟙 X

variable [S.Decomposes]

omit [MonoidalPreadditive C] in
theorem test_ext (F : C ⥤ C) [F.Additive] {f d : F.obj X ⟶ Y}
    (e : ∀ ⦃g : G⦄ ⦃A : C⦄, S.P g A → ∀ s : A ⟶ X, F.map s ≫ f = F.map s ≫ d) : f = d := by
  obtain ⟨n,A,t,h,r,s,q⟩ := Decomposes.pieces (S := S) X
  rw [← id_comp f,← id_comp d,← F.map_id,← q,Functor.map_sum,Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Functor.map_comp,assoc,assoc,e (h i)]

variable (u : ∀ g, S.obj g X ⟶ X)

@[reassoc] theorem beta_any (a : S.P g A) (b : S.P h B) (f : A ⟶ B) :
    X ◁ f ≫ S.beta b (u h) = S.beta a (u g) ≫ f ▷ X := by
  by_cases t : g = h
  · subst h
    exact S.beta_nat a b _ f
  · rw [Decomposes.orthogonal (S := S) a b t f]
    simp

theorem exists_extension (Y : C) :
    ∃ z : X ⊗ Y ⟶ Y ⊗ X, ∀ ⦃g : G⦄ ⦃A : C⦄ (a : S.P g A) (f : A ⟶ Y),
      X ◁ f ≫ z = S.beta a (u g) ≫ f ▷ X := by
  obtain ⟨n,B,t,h,r,s,q⟩ := Decomposes.pieces (S := S) Y
  refine ⟨∑ i, X ◁ r i ≫ S.beta (h i) (u (t i)) ≫ s i ▷ X,?_⟩
  intro g A a f
  rw [Preadditive.comp_sum]
  calc
    _ = ∑ i, S.beta a (u g) ≫ (f ≫ r i ≫ s i) ▷ X := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← whiskerLeft_comp_assoc,S.beta_any_assoc u a,← comp_whiskerRight,assoc]
    _ = _ := by rw [← Preadditive.comp_sum,← sum_whiskerRight,← Preadditive.comp_sum,q,comp_id]

def extend (Y : C) := (S.exists_extension u Y).choose

@[reassoc] theorem extend_app (a : S.P g A) (f : A ⟶ Y) :
    X ◁ f ≫ S.extend u Y = S.beta a (u g) ≫ f ▷ X := (S.exists_extension u Y).choose_spec a f

theorem extend_beta (a : S.P g A) : S.extend u A = S.beta a (u g) := by
  simpa using S.extend_app u a (𝟙 A)

@[reassoc] theorem extend_nat (f : A ⟶ B) :
    X ◁ f ≫ S.extend u B = S.extend u A ≫ f ▷ X := by
  apply S.test_ext (tensorLeft X)
  intro g E e i
  change X ◁ i ≫ _ = X ◁ i ≫ _
  rw [← whiskerLeft_comp_assoc,S.extend_app u e,S.extend_app_assoc u e,comp_whiskerRight]

theorem seq_left (f : A ⟶ B) (E : C) :
    X ◁ f ▷ E ≫ seq (S.extend u B) (S.extend u E) =
      seq (S.extend u A) (S.extend u E) ≫ (f ▷ E) ▷ X := by
  unfold seq
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,S.extend_nat,
    comp_whiskerRight,assoc,associator_naturality_left_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [assoc]

theorem seq_right (E : C) (f : A ⟶ B) :
    X ◁ E ◁ f ≫ seq (S.extend u E) (S.extend u B) =
      seq (S.extend u E) (S.extend u A) ≫ (E ◁ f) ▷ X := by
  unfold seq
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc,← whiskerLeft_comp_assoc,S.extend_nat,whiskerLeft_comp,
    assoc,associator_inv_naturality_middle]
  simp only [assoc]

theorem extend_tensor
    (d : ∀ ⦃g h k : G⦄ (p : g * h = k) ⦃A B : C⦄ (a : S.P h A) (b : S.P g B),
      S.beta (S.prod p a b) (u k) = seq (S.beta a (u h)) (S.beta b (u g))) (A B : C) :
    S.extend u (A ⊗ B) = seq (S.extend u A) (S.extend u B) := by
  apply S.test_ext (tensorRight B ⋙ tensorLeft X) (X := A)
  intro h D a i
  change X ◁ i ▷ B ≫ _ = X ◁ i ▷ B ≫ _
  rw [S.extend_nat,S.seq_left]
  congr 1
  apply S.test_ext (tensorLeft D ⋙ tensorLeft X) (X := B)
  intro g E b j
  change X ◁ D ◁ j ≫ _ = X ◁ D ◁ j ≫ _
  rw [S.extend_nat,S.seq_right,S.extend_beta u (S.prod rfl a b),
    S.extend_beta u a,S.extend_beta u b,d rfl a b]

end CatLib.GradedCentralizer
