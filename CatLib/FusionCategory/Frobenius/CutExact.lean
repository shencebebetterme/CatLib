/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:42:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutFits

/-! # Kernels and images on the two sides of the cut

Split sequences are preserved by the outer functor, tensoring and
passage to a multiplicity space. This gives concrete linear maps for
every piece of a refinement.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Split
variable {C : Type*} [Category* C] [Abelian C] {A B D : C}

def Complement (i : A ⟶ B) (p : B ⟶ D) : Prop :=
  i ≫ p = 0 ∧ ∃ (r : B ⟶ A) (s : D ⟶ B), r ≫ i + p ≫ s = 𝟙 B

theorem Complement.columns {i : A ⟶ B} {p : B ⟶ D} (h : Complement i p)
    (k : Type*) [Field k] [Linear k C] (F : C ⥤ C) [F.Additive] (Y : C) :
    LinearMap.range (Linear.rightComp k Y (F.map i)) =
      LinearMap.ker (Linear.rightComp k Y (F.map p)) := by
  obtain ⟨he,r,s,hs⟩ := h
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (_ ≫ _) ≫ F.map _ = 0
    rw [Category.assoc, ← F.map_comp, he, F.map_zero, comp_zero]
  · intro hx
    change x ≫ F.map p = 0 at hx
    refine ⟨x ≫ F.map r, ?_⟩
    have hh := congrArg (fun u => x ≫ F.map u) hs
    rw [F.map_add, F.map_comp, F.map_comp, F.map_id, Preadditive.comp_add,
      ← Category.assoc x (F.map p), hx, zero_comp, add_zero, Category.comp_id] at hh
    rw [Linear.rightComp_apply, Category.assoc]
    exact hh

theorem from_epi (q : B ⟶ D) [IsSplitEpi q] :
    ∃ (A : C) (i : A ⟶ B), IsSplitMono i ∧ Complement i q := by
  let f := 𝟙 B - q ≫ section_ q
  have h : f ≫ q = 0 := by
    unfold f
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      IsSplitEpi.id, Category.comp_id, sub_self]
  let r := kernel.lift q f h
  have he : r ≫ kernel.ι q = f := kernel.lift_ι ..
  refine ⟨_, kernel.ι q, IsSplitMono.mk' ⟨r, (cancel_mono (kernel.ι q)).mp ?_⟩,
    kernel.condition q, r, section_ q, ?_⟩
  · rw [Category.assoc, he, Category.id_comp]
    unfold f
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, kernel.condition,
      zero_comp, sub_zero]
  · rw [he, sub_add_cancel]

theorem from_mono (i : A ⟶ B) [IsSplitMono i] :
    ∃ (D : C) (q : B ⟶ D), IsSplitEpi q ∧ Complement i q := by
  let f := 𝟙 B - retraction i ≫ i
  have h : i ≫ f = 0 := by
    unfold f
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, IsSplitMono.id,
      Category.id_comp, sub_self]
  let r := cokernel.desc i f h
  have he : cokernel.π i ≫ r = f := cokernel.π_desc ..
  refine ⟨_, cokernel.π i, IsSplitEpi.mk' ⟨r, (cancel_epi (cokernel.π i)).mp ?_⟩,
    cokernel.condition i, retraction i, r, ?_⟩
  · rw [← Category.assoc, he, Category.comp_id]
    unfold f
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, cokernel.condition,
      comp_zero, sub_zero]
  · rw [he, add_sub_cancel]

end Split

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) (X Y : C) (j : SimpleClass C) {A B D : C} {i : A ⟶ B} {p : B ⟶ D}

theorem left_exact (E : C) (h : Complement i p) :
    LinearMap.range (c.move (k := k) X Y j i (𝟙 E)) =
      LinearMap.ker (c.move (k := k) X Y j p (𝟙 E)) := by
  have he := h.columns k (tensorRight ((X ⊗ Y) ⊗ E) ⋙ c.F) j.rep
  simp only [move, sides, whiskerLeft_id]
  erw [tensorHom_id, tensorHom_id]
  exact he

theorem right_exact (E : C) (h : Complement i p) :
    LinearMap.range (c.move (k := k) X Y j (𝟙 E) i) =
      LinearMap.ker (c.move (k := k) X Y j (𝟙 E) p) := by
  have he := h.columns k (tensorLeft (X ⊗ Y) ⋙ tensorLeft E ⋙ c.F) j.rep
  simp only [move, sides, id_tensorHom]
  exact he

theorem move_square {E H : C} (i : A ⟶ B) (g : E ⟶ H)
    (x : j.rep ⟶ (c.surround A E).F.obj (X ⊗ Y)) :
    c.move (k := k) X Y j (𝟙 B) g (c.move (k := k) X Y j i (𝟙 E) x) =
      c.move (k := k) X Y j i (𝟙 H) (c.move (k := k) X Y j (𝟙 A) g x) := by
  simp only [move, Linear.rightComp_apply, Category.assoc, sides_comp, Category.id_comp,
    Category.comp_id]

end CatLib.Frobenius.TensorCut
