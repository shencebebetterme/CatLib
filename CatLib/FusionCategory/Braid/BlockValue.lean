/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:10:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.ScalarMonodromy
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Scalar monodromy on tensor products of commuting blocks -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open Idempotents BraidedCategory
variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] {X Y U V : C} {r : kˣ}

def Value (r : kˣ) (p : X ⟶ X) (q : Y ⟶ Y) :=
  (p ⊗ₘ q) ≫ (doubleBraiding X Y).hom = (r : k) • (p ⊗ₘ q)

/-- Restricting to a pair of summands recovers the scalar on the
corresponding block of double braiding. -/
theorem value_iff (i : U ⟶ X) (a : X ⟶ U) (ia : i ≫ a = 𝟙 _)
    (j : V ⟶ Y) (b : Y ⟶ V) (jb : j ≫ b = 𝟙 _) :
    Value r (a ≫ i) (b ≫ j) ↔ ScalarMonodromy r U V := by
  have nat : (i ⊗ₘ j) ≫ (doubleBraiding X Y).hom = (doubleBraiding U V).hom ≫ (i ⊗ₘ j) := by
    change (i ⊗ₘ j) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      ((β_ U V).hom ≫ (β_ V U).hom) ≫ _
    rw [← Category.assoc,braiding_naturality,Category.assoc,braiding_naturality,Category.assoc]
  have z : (i ⊗ₘ j) ≫ (a ⊗ₘ b) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom,ia,jb,id_tensorHom_id]
  unfold Value ScalarMonodromy
  rw [← tensorHom_comp_tensorHom,Category.assoc,nat]
  constructor
  · intro h
    have t := congrArg (fun f => (i ⊗ₘ j) ≫ f ≫ (a ⊗ₘ b)) h
    rw [Category.assoc,Category.assoc,z,Category.comp_id,← Category.assoc,z,
      Category.id_comp,Linear.smul_comp,Category.assoc,z,Category.comp_id,
      Linear.comp_smul,z] at t
    exact t
  · intro h
    rw [h,Linear.smul_comp,Category.id_comp,Linear.comp_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]

theorem value_tensor {p q : X ⟶ X} {v w : Y ⟶ Y} {s : kˣ}
    (ip : p ≫ p = p) (iq : q ≫ q = q) (iv : v ≫ v = v) (iw : w ≫ w = w)
    (comm : Centralizes X Y) (x : Value r p q) (y : Value s v w) :
    Value (r*s) (p ⊗ₘ v) (q ⊗ₘ w) := by
  obtain ⟨P,i,a,ia,ai⟩ := IsIdempotentComplete.idempotents_split X p ip
  obtain ⟨Q,j,b,jb,bj⟩ := IsIdempotentComplete.idempotents_split X q iq
  obtain ⟨V,l,c,lc,cl⟩ := IsIdempotentComplete.idempotents_split Y v iv
  obtain ⟨W,m,d,md,dm⟩ := IsIdempotentComplete.idempotents_split Y w iw
  have h : ScalarMonodromy r P Q := (value_iff i a ia j b jb).mp (by rw [ai,bj]; exact x)
  have g : ScalarMonodromy s V W := (value_iff l c lc m d md).mp (by rw [cl,dm]; exact y)
  have z : Value (1 : kˣ) p w := by
    unfold Value; rw [show (doubleBraiding X Y).hom = 𝟙 _ from comm]; simp
  have t : Value (1 : kˣ) q v := by
    unfold Value; rw [show (doubleBraiding X Y).hom = 𝟙 _ from comm]; simp
  have u := (value_iff (r := (1 : kˣ)) i a ia m d md).mp (by rw [ai,dm]; exact z)
  have e := (value_iff (r := (1 : kˣ)) j b jb l c lc).mp (by rw [bj,cl]; exact t)
  have prod := (h.tensor_right u).tensor_left (e.symm.tensor_right g)
  rw [mul_one,one_mul] at prod
  have eq := (value_iff (i ⊗ₘ l) (a ⊗ₘ c) (by rw [tensorHom_comp_tensorHom,ia,lc,id_tensorHom_id])
    (j ⊗ₘ m) (b ⊗ₘ d) (by rw [tensorHom_comp_tensorHom,jb,md,id_tensorHom_id])).mpr prod
  rwa [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,ai,cl,bj,dm] at eq

end CatLib.DiagonalBraid
