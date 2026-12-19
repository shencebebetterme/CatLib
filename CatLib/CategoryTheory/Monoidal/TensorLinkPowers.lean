/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:46:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkLinear

/-! # Transport along duality and concatenation of tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 950000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {A B U V X Y Z W : C} {A' B' U' V' X' Y' Z' W' : D}
set_option backward.isDefEq.respectTransparency false
variable {P : TensorLink F X X'} {Q : TensorLink F Y Y'} {R : TensorLink F Z Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : Y ⟶ Z} {b : Y' ⟶ Z'}

def tower (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n+1 => tower X n ⊗ X

def power (P : TensorLink F X X') (n : ℕ) : TensorLink F (tower X n) (tower X' n) :=
  match n with
  | 0 => unit F
  | n+1 => (power P n).mul P

theorem concat (P : TensorLink F X X') (n m : ℕ) :
    ∃ (u : tower X n ⊗ tower X m ≅ tower X (n+m))
      (v : tower X' n ⊗ tower X' m ≅ tower X' (n+m)),
      ((P.power n).mul (P.power m)).Pairs (P.power (n+m)) u.hom v.hom := by
  induction m with
  | zero => exact ⟨ρ_ _,ρ_ _,right_pair _⟩
  | succ m ih =>
    obtain ⟨u,v,h⟩ := ih
    exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso u X,
      (α_ _ _ _).symm ≪≫ whiskerRightIso v X',
      (assoc_pair (P.power n) (P.power m) P).inv.comp (h.right P)⟩

section Duality
variable [ExactPairing X X] [ExactPairing X' X']

structure Dual (P : TensorLink F X X') : Prop where
  cup : (unit F).Pairs (P.mul P) (η_ X X) (η_ X' X')
  cap : (P.mul P).Pairs (unit F) (ε_ X X) (ε_ X' X')

theorem Dual.rotate (d : P.Dual) {f : Y ⊗ X ⟶ Z} (h : (Q.mul P).Lifts R f) :
    Q.Lifts (R.mul P) (tensorRightHomEquiv Y X X Z f) := by
  obtain ⟨g,h⟩ := h
  exact ⟨_,Q.right_pair.inv.comp ((d.cup.left Q).comp
    ((assoc_pair Q P P).inv.comp (h.right P)))⟩

theorem Dual.unrotate (d : P.Dual) {f : Y ⟶ Z ⊗ X} (h : Q.Lifts (R.mul P) f) :
    (Q.mul P).Lifts R ((tensorRightHomEquiv Y X X Z).symm f) := by
  obtain ⟨g,h⟩ := h
  exact ⟨_,(h.right P).comp ((assoc_pair R P P).comp
    ((d.cap.left R).comp R.right_pair))⟩

def FullPair (P : TensorLink F X X') (Q : TensorLink F Y Y') := ∀ f, P.Lifts Q f

theorem Dual.slide (d : P.Dual) (Q : TensorLink F Y Y') (R : TensorLink F Z Z') :
    (Q.mul P).FullPair R ↔ Q.FullPair (R.mul P) := by
  constructor
  · intro h f
    obtain ⟨f,rfl⟩ := (tensorRightHomEquiv Y X X Z).surjective f
    exact d.rotate (h f)
  · intro h f
    obtain ⟨f,rfl⟩ := (tensorRightHomEquiv Y X X Z).symm.surjective f
    exact d.unrotate (h f)

theorem Dual.shift (d : P.Dual) (n m t : ℕ) :
    (P.power (n+t)).FullPair (P.power m) ↔ (P.power n).FullPair (P.power (m+t)) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ, power,d.slide,← power,ih,Nat.succ_add]
    rfl

theorem Dual.square (d : P.Dual) (n : ℕ) (h : (P.power (n+n+n)).FullPair (P.power (n+n+n))) :
    (P.power (n+n)).FullPair ((P.power (n+n)).mul (P.power (n+n))) := by
  obtain ⟨u,v,t⟩ := P.concat (n+n) (n+n)
  have a := (d.shift (n+n) (n+n+n) n).mp h
  rw [show n+n+n+n = n+n+(n+n) by omega] at a
  intro f
  have l := (a (f ≫ u.hom)).comp (show (P.power _).Lifts _ u.inv from ⟨_,t.inv⟩)
  rwa [assoc,Iso.hom_inv_id,comp_id] at l

end Duality

section Crossing
variable [BraidedCategory C] [BraidedCategory D]
open BraidedCategory

def Cross (P : TensorLink F X X') (Q : TensorLink F Y Y') :=
  (P.mul Q).Pairs (Q.mul P) (β_ X Y).hom (β_ X' Y').hom

theorem Cross.mul_left (h : P.Cross R) (t : Q.Cross R) : (P.mul Q).Cross R := by
  unfold Cross
  rw [braiding_tensor_left_hom,braiding_tensor_left_hom]
  exact (assoc_pair P Q R).comp ((Pairs.left t P).comp ((assoc_pair P R Q).inv.comp
    ((Pairs.right h Q).comp (assoc_pair R P Q))))

theorem Cross.mul_right (h : P.Cross Q) (t : P.Cross R) : P.Cross (Q.mul R) := by
  unfold Cross
  rw [braiding_tensor_right_hom,braiding_tensor_right_hom]
  exact (assoc_pair P Q R).inv.comp ((Pairs.right h R).comp ((assoc_pair Q P R).comp
    ((Pairs.left t Q).comp (assoc_pair Q R P).inv)))

theorem Cross.powers (h : P.Cross Q) (n m : ℕ) : (P.power n).Cross (Q.power m) := by
  induction n with
  | zero =>
    rw [power]
    unfold Cross
    simp only [tower,braiding_tensorUnit_left]
    exact (left_pair (Q.power m)).comp (right_pair _).inv
  | succ n ih =>
    rw [power]
    apply ih.mul_left
    clear ih
    induction m with
    | zero =>
      rw [power]
      unfold Cross
      simp only [tower,braiding_tensorUnit_right]
      exact (right_pair P).comp (left_pair _).inv
    | succ m t => rw [power]; exact t.mul_right h

end Crossing

end CatLib.TensorLink
