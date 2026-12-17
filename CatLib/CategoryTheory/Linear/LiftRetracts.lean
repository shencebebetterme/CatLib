/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:35:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.LiftIdempotents
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Retract

/-! # Images of summands under a full additive functor

In a Hom-finite category idempotents lift through a full functor. This
makes its essential image closed under summands if the source is already
idempotent complete. The argument does not require an abelian source.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [IsIdempotentComplete C] {X : C} {Y : D}

/-- A split idempotent on an indecomposable object is trivial. -/
theorem idempotent_trivial [HasBinaryBiproducts C] (h : Indecomposable X) (p : X ⟶ X)
    (hp : p ≫ p = p) : p = 0 ∨ p = 𝟙 X := by
  obtain ⟨A,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X p hp
  obtain ⟨B,j,s,js,sj⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - p)
    (idem_of_id_sub_idem p hp)
  have ip : i ≫ p = i := by rw [← ri, ← Category.assoc, ir, Category.id_comp]
  have jp : j ≫ p = 0 := by
    have e : j ≫ (𝟙 X - p) = j := by rw [← sj, ← Category.assoc, js, Category.id_comp]
    rw [Preadditive.comp_sub, Category.comp_id] at e
    exact sub_eq_self.mp e
  have cross : i ≫ s = 0 := by
    have e : i ≫ s ≫ j = 0 := by rw [sj, Preadditive.comp_sub, ip, Category.comp_id, sub_self]
    simpa only [Category.assoc, js, Category.comp_id, zero_comp] using congrArg (· ≫ s) e
  have jr : j ≫ r = 0 := by
    have e : j ≫ r ≫ i = 0 := by rw [ri,jp]
    simpa only [Category.assoc, ir, Category.comp_id, zero_comp] using congrArg (· ≫ r) e
  let e : X ≅ A ⊞ B := {
    hom := biprod.lift r s
    inv := biprod.desc i j
    hom_inv_id := by rw [biprod.lift_desc,ri,sj,add_sub_cancel]
    inv_hom_id := by ext <;> simp [ir,js,cross,jr] }
  rcases h.2 A B e with z | z
  · left
    rw [← ri, z.eq_of_tgt r 0, zero_comp]
  · right
    have eq : 𝟙 X - p = 0 := by rw [← sj, z.eq_of_tgt s 0, zero_comp]
    exact (sub_eq_zero.mp eq).symm

variable (k : Type*) [Field k] [Linear k C] [FiniteDimensional k (End X)]
    (F : C ⥤ D) [F.Full] [F.Additive]

omit [IsIdempotentComplete C] [F.Additive] [Preadditive D] in
include k in
theorem lift_projector (p : F.obj X ⟶ F.obj X) (hp : p ≫ p = p) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ F.map q = p := by
  obtain ⟨x,hx⟩ := F.map_surjective p
  have e : IsIdempotentElem (F.mapEnd X (End.of x)) := by
    apply End.ext
    change F.map x ≫ F.map x = F.map x
    rw [hx,hp]
  obtain ⟨q, q2, hq⟩ := lift_idempotent k (F.mapEnd X) (End.of x) e
  exact ⟨q.asHom,congrArg End.asHom q2.eq,(congrArg End.asHom hq).trans hx⟩

omit [F.Additive] [Preadditive D] in
include k in
theorem lift_retract (r : Retract Y (F.obj X)) :
    ∃ Z : C, Nonempty (Retract Z X) ∧ Nonempty (F.obj Z ≅ Y) := by
  obtain ⟨p,hp,e⟩ := lift_projector k F (r.r ≫ r.i)
    (by rw [Category.assoc, ← Category.assoc r.i, r.retract, Category.id_comp])
  obtain ⟨Z,i,s,split,si⟩ := IsIdempotentComplete.idempotents_split X p hp
  refine ⟨Z,⟨⟨i,s,split⟩⟩,⟨⟨F.map i ≫ r.r, r.i ≫ F.map s, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← e, ← F.map_comp, ← F.map_comp,
      ← si, Category.assoc, split, Category.comp_id, split, F.map_id]
  · rw [Category.assoc, ← Category.assoc (F.map s), ← F.map_comp, si, e,
      Category.assoc, ← Category.assoc r.i, r.retract, Category.id_comp]

include k in
theorem image_idempotent_trivial [HasBinaryBiproducts C] (h : Indecomposable X)
    (p : F.obj X ⟶ F.obj X) (hp : p ≫ p = p) : p = 0 ∨ p = 𝟙 _ := by
  obtain ⟨q,hq,rfl⟩ := lift_projector k F p hp
  rcases idempotent_trivial h q hq with rfl | rfl
  · exact Or.inl (F.map_zero _ _)
  · exact Or.inr (F.map_id _)

end CatLib
