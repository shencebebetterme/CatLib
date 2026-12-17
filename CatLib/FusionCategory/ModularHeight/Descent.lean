/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:05:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import Mathlib.CategoryTheory.Retract

/-! # Descending pivotal structures through dominant functors

A family of monoidal bidual comparisons on a tensor functor can be
extended to all retracts of objects in its image provided naturality
holds at maps to the tensor unit. To test naturality at an arbitrary
map we close it with a cap, then use nondegeneracy of the cap.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalDescent
open CategoryTheory MonoidalCategory FusionCenter Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Retracts
variable {I D : Type*} [Category* D] (V : I → D) (H : D ⥤ D)
    (j : ∀ X, V X ≅ H.obj (V X))
    (nat : ∀ {X Y} (f : V X ⟶ V Y), f ≫ (j Y).hom = (j X).hom ≫ H.map f)

include nat in
/-- A natural family defined on all morphisms between the objects of a
retract-dense family extends to a natural isomorphism. -/
theorem extend (dom : ∀ A, ∃ X, Nonempty (Retract A (V X))) :
    ∃ q : 𝟭 D ≅ H, ∀ X, q.hom.app (V X) = (j X).hom := by
  choose R hR using dom
  let r (A : D) := (hR A).some
  let p (A : D) := (r A).i ≫ (j (R A)).hom ≫ H.map (r A).r
  have comp (A : D) (Y : I) (f : A ⟶ V Y) :
      p A ≫ H.map f = f ≫ (j Y).hom := by
    unfold p
    rw [Category.assoc, Category.assoc, ← H.map_comp,
      ← nat, Category.assoc, Retract.retract_assoc]
  have back (A : D) (Y : I) (f : V Y ⟶ A) :
      f ≫ p A = (j Y).hom ≫ H.map f := by
    unfold p
    rw [← Category.assoc, ← Category.assoc, nat, Category.assoc, ← H.map_comp,
      Category.assoc, Retract.retract, Category.comp_id]
  let e (A : D) : A ≅ H.obj A := {
    hom := p A
    inv := H.map (r A).i ≫ (j (R A)).inv ≫ (r A).r
    hom_inv_id := by
      rw [← Category.assoc, comp, Category.assoc, Iso.hom_inv_id_assoc, Retract.retract]
    inv_hom_id := by
      rw [Category.assoc, Category.assoc, back, Iso.inv_hom_id_assoc, ← H.map_comp,
        Retract.retract, H.map_id] }
  have hn {A B : D} (f : A ⟶ B) : f ≫ p B = p A ≫ H.map f := by
    have h := comp A (R B) (f ≫ (r B).i)
    rw [H.map_comp, ← Category.assoc] at h
    apply (cancel_mono (H.map (r B).i)).mp
    rw [Category.assoc, comp, ← Category.assoc, ← h]
  refine ⟨NatIso.ofComponents e (fun f => hn f), fun X => ?_⟩
  change p (V X) = _
  simpa only [Category.id_comp, H.map_id, Category.comp_id] using back (V X) X (𝟙 _)

end Retracts

section Duality
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal]
    (j : ∀ X, F.obj X ≅ (doubleDual D).obj (F.obj X))
    (tensor : ∀ X Y, μ F X Y ≫ (j (X ⊗ Y)).hom =
      ((j X).hom ⊗ₘ (j Y).hom) ≫ (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫
        (doubleDual D).map (μ F X Y))
    (u : 𝟙_ D ≅ (doubleDual D).obj (𝟙_ D))
    (cap : ∀ X (f : F.obj X ⟶ 𝟙_ D), f ≫ u.hom = (j X).hom ≫ (doubleDual D).map f)

include tensor cap in
omit [RightRigidCategory C] in
theorem tensor_cap (X Y : C) (f : F.obj X ⊗ F.obj Y ⟶ 𝟙_ D) :
    f ≫ u.hom = ((j X).hom ⊗ₘ (j Y).hom) ≫ (doubleDualTensor _ _).hom ≫
      (doubleDual D).map f := by
  have h := μ F X Y ≫= cap (X ⊗ Y) (Functor.OplaxMonoidal.δ F X Y ≫ f)
  rw [← Category.assoc, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp,
    ← Category.assoc, tensor, Category.assoc, Category.assoc, ← Functor.map_comp,
    Functor.Monoidal.μ_δ_assoc] at h
  exact h

include tensor cap in
/-- Testing at the caps suffices for arbitrary maps between free objects. -/
theorem natural {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    f ≫ (j Y).hom = (j X).hom ≫ (doubleDual D).map f := by
  let H := doubleDual D
  let T := (Yᘁ : C)
  let p := mapExactPairing F Y T
  let v : F.obj T ⊗ F.obj Y ⟶ 𝟙_ D := p.evaluation'
  let w := (j X).hom ≫ H.map f ≫ (j Y).inv
  have eq : (𝟙 (F.obj T) ⊗ₘ f) ≫ v = (𝟙 (F.obj T) ⊗ₘ w) ≫ v := by
    apply (cancel_mono u.hom).mp
    rw [tensor_cap F j tensor u cap T X, Category.assoc _ v,
      tensor_cap F j tensor u cap T Y, Functor.map_comp, ← Category.assoc _ ((doubleDual D).map _),
      ← doubleDualTensor_natural, Category.assoc, ← Category.assoc _ (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      ← Category.assoc (𝟙 _ ⊗ₘ w), tensorHom_comp_tensorHom, Category.id_comp,
      (doubleDual D).map_id, Category.comp_id]
    simp only [w, H, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [id_tensorHom, id_tensorHom] at eq
  let l : HasLeftDual (F.obj T) := ⟨F.obj Y⟩
  have same : f = w := by
    apply (cancel_mono (ρ_ (F.obj Y)).inv).mp
    exact (@tensorLeftHomEquiv_whiskerLeft_comp_evaluation D _ _ _ _ l f).symm.trans
      ((congrArg (tensorLeftHomEquiv _ _ _ _) eq).trans
        (@tensorLeftHomEquiv_whiskerLeft_comp_evaluation D _ _ _ _ l w))
  rw [show f ≫ (j Y).hom = w ≫ (j Y).hom from same =≫ _]
  simp [w, H]

include tensor cap in
/-- Descent along a strong monoidal functor whose image generates under retracts. -/
theorem exists_pivot (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X))) :
    ∃ q : PivotalStructure D, ∀ X, q.iso.hom.app (F.obj X) = (j X).hom := by
  obtain ⟨q, hq⟩ := extend F.obj (doubleDual D) j (natural F j tensor u cap) dom
  refine ⟨⟨q, ?_⟩, hq⟩
  have h (X Y : C) : q.hom.app (F.obj X ⊗ F.obj Y) =
      (q.hom.app (F.obj X) ⊗ₘ q.hom.app (F.obj Y)) ≫ (doubleDualTensor _ _).hom := by
    apply (cancel_mono ((doubleDual D).map (μ F X Y))).mp
    rw [← q.hom.naturality, hq, hq, hq, Functor.id_map, tensor, Category.assoc]
  intro A B
  obtain ⟨X, ⟨i⟩⟩ := dom A
  obtain ⟨Y, ⟨l⟩⟩ := dom B
  have split : (i.i ⊗ₘ l.i) ≫ (i.r ⊗ₘ l.r) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, i.retract, l.retract, tensorHom_id, id_whiskerRight]
  let : IsSplitEpi (i.r ⊗ₘ l.r) := IsSplitEpi.mk' ⟨_, split⟩
  apply (cancel_epi (i.r ⊗ₘ l.r)).mp
  change (𝟭 D).map (i.r ⊗ₘ l.r) ≫ _ = _
  rw [q.hom.naturality, h, Category.assoc, ← doubleDualTensor_natural,
    ← Category.assoc, tensorHom_comp_tensorHom, ← q.hom.naturality, ← q.hom.naturality,
    ← Category.assoc, tensorHom_comp_tensorHom]
  rfl

end Duality
end CatLib.PivotalDescent
