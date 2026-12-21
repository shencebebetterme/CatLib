/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:34:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveNakayama
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda

/-! # The coend of the dual representable copower

By the copower universal property, a component with target Z is a
linear map Hom(V,X)* → Hom(X,Z). The universal family is defined on
projectives by the inverse of the Nakayama pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveNakayama
open CategoryTheory Category Limits Preadditive
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C]

variable {V D Z : C}

/-- The cowedge equation after transposing the copower. -/
def Dinatural (u : ∀ X, Module.Dual k (V ⟶ X) →ₗ[k] (X ⟶ Z)) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y) (a : Module.Dual k (V ⟶ Y)),
    u X (a.comp (Linear.rightComp k V f)) = f ≫ u Y a

namespace Pair
variable (d : Pair k V D)

theorem desc_exists (X : C) (w : Module.Dual k (V ⟶ X)) :
    ∃ t : X ⟶ D, ∀ (P : C) [Projective P] (f : P ⟶ X),
      d.form P (f ≫ t) = w.comp (Linear.rightComp k V f) := by
  let e (P : C) [Projective P] (f : P ⟶ X) :=
    (d.form P).symm (w.comp (Linear.rightComp k V f))
  obtain ⟨t,h⟩ := exists_hom_of_projective_yoneda e (by
    intro P Q _ _ f g
    apply (d.form P).injective
    ext a
    rw [d.natural]
    simp only [e,LinearEquiv.apply_symm_apply,LinearMap.comp_apply]
    exact congrArg w (assoc a f g).symm)
  exact ⟨t,fun P _ f => by rw [← h]; exact (d.form P).apply_symm_apply _⟩



def desc (X : C) (w : Module.Dual k (V ⟶ X)) : X ⟶ D := (d.desc_exists X w).choose

theorem desc_spec {P X : C} [Projective P] (f : P ⟶ X) (w : Module.Dual k (V ⟶ X)) :
    d.form P (f ≫ d.desc X w) = w.comp (Linear.rightComp k V f) :=
  (d.desc_exists X w).choose_spec P f

def ι (X : C) : Module.Dual k (V ⟶ X) →ₗ[k] (X ⟶ D) where
  toFun := d.desc X
  map_add' u v := by
    apply (cancel_epi (Projective.π X)).mp
    apply (d.form _).injective
    rw [comp_add,map_add,desc_spec,desc_spec,desc_spec]
    rfl
  map_smul' r u := by
    apply (cancel_epi (Projective.π X)).mp
    apply (d.form _).injective
    rw [Linear.comp_smul,map_smul,desc_spec,desc_spec]
    rfl

theorem ι_natural : Dinatural d.ι := by
  intro X Y f w
  apply (cancel_epi (Projective.π X)).mp
  apply (d.form _).injective
  change d.form _ (_ ≫ d.desc _ _) = d.form _ (_ ≫ f ≫ d.desc Y w)
  rw [← assoc _ f,desc_spec,desc_spec]
  ext a
  exact congrArg w (assoc a _ _)

theorem ι_projective (P : C) [Projective P] (w : Module.Dual k (V ⟶ P)) :
    d.ι P w = (d.form P).symm w := by
  apply (d.form P).injective
  change d.form P (d.desc P w) = _
  rw [← id_comp (d.desc P w),desc_spec,LinearEquiv.apply_symm_apply]
  ext a
  exact congrArg w (comp_id a)

theorem coend (u : ∀ X, Module.Dual k (V ⟶ X) →ₗ[k] (X ⟶ Z)) (h : Dinatural u) :
    ∃! t : D ⟶ Z, ∀ X w, d.ι X w ≫ t = u X w := by
  let e (P : C) [Projective P] (f : P ⟶ D) := u P (d.form P f)
  obtain ⟨t,w⟩ := exists_hom_of_projective_yoneda e (by
    intro P Q _ _ f g
    unfold e
    rw [← h]
    congr 1
    ext a
    exact d.natural f g a)
  refine ⟨t,?_,?_⟩
  · intro X v
    apply (cancel_epi (Projective.π X)).mp
    rw [← assoc,← w,← h]
    unfold e
    rw [show d.ι X v = d.desc X v from rfl,desc_spec]
  · intro s hs
    apply (cancel_epi (Projective.π D)).mp
    rw [← w]
    unfold e
    rw [← hs,d.ι_projective,LinearEquiv.symm_apply_apply]

end Pair
end CatLib.ProjectiveNakayama
