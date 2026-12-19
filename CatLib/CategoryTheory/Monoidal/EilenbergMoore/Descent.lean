/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:45:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Product
public import CatLib.CategoryTheory.Monoidal.Polyad.Projection

/-! # Descent of bilinear maps along reflexive presentations -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {A B D E H : T.Algebra}

theorem Bilin.of_pre {f : A.A ⊗ B.A ⟶ D.A} (u : E ⟶ A) (v : H ⟶ B)
    (epi : Epi (T.map u.f ⊗ₘ T.map v.f))
    (h : Bilin E H D ((u.f ⊗ₘ v.f) ≫ f)) : Bilin A B D f := by
  unfold Bilin
  apply (cancel_epi (T.map u.f ⊗ₘ T.map v.f)).mp
  rw [tensorHom_comp_tensorHom_assoc,u.h,v.h,← tensorHom_comp_tensorHom,assoc,h,
    μ_natural_assoc,T.map_comp,assoc]

variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

variable [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
variable {r s : E ⟶ A} {p : A ⟶ H} {f : A.A ⊗ B.A ⟶ D.A}

theorem first (w : ReflexiveQuotient r.f s.f p.f) (h : Bilin A B D f)
    (e : (r.f ▷ B.A) ≫ f = (s.f ▷ B.A) ≫ f) :
    ∃ g, Bilin H B D g ∧ (p.f ▷ B.A) ≫ g = f := by
  have d : ReflexiveQuotient (r.f ▷ B.A) (s.f ▷ B.A) (p.f ▷ B.A) := w.map (tensorRight B.A)
  refine ⟨d.desc f e, Bilin.of_pre p (𝟙 B) ?_ ?_, d.fac f e⟩
  · rw [Monad.Algebra.id_f,T.map_id,tensorHom_id]
    exact ((w.map T.toFunctor).map (tensorRight (T.obj B.A))).epi
  · rw [Monad.Algebra.id_f,tensorHom_id,d.fac]
    exact h

theorem second {f : B.A ⊗ A.A ⟶ D.A} (w : ReflexiveQuotient r.f s.f p.f) (h : Bilin B A D f)
    (e : (B.A ◁ r.f) ≫ f = (B.A ◁ s.f) ≫ f) :
    ∃ g, Bilin B H D g ∧ (B.A ◁ p.f) ≫ g = f := by
  have d : ReflexiveQuotient (B.A ◁ r.f) (B.A ◁ s.f) (B.A ◁ p.f) := w.map (tensorLeft B.A)
  refine ⟨d.desc f e, Bilin.of_pre (𝟙 B) p ?_ ?_, d.fac f e⟩
  · rw [Monad.Algebra.id_f,T.map_id,id_tensorHom]
    exact ((w.map T.toFunctor).map (tensorLeft (T.obj B.A))).epi
  · rw [Monad.Algebra.id_f,id_tensorHom,d.fac]
    exact h


theorem both {J K : T.Algebra} {u v : J ⟶ B} {t : B ⟶ K}
    (w : ReflexiveQuotient r.f s.f p.f) (z : ReflexiveQuotient u.f v.f t.f)
    (h : Bilin A B D f) (e : (r.f ⊗ₘ u.f) ≫ f = (s.f ⊗ₘ v.f) ≫ f) :
    ∃ g, Bilin H K D g ∧ (p.f ⊗ₘ t.f) ≫ g = f := by
  let := w.pair
  let := z.pair
  obtain ⟨a,ar,as'⟩ := IsReflexivePair.common_section r.f s.f
  obtain ⟨b,bu,bv⟩ := IsReflexivePair.common_section u.f v.f
  obtain ⟨k,hk,ek⟩ := first w h (by
    have m := (E.A ◁ b) ≫= e
    rw [whiskerLeft_comp_tensorHom_assoc,whiskerLeft_comp_tensorHom_assoc,
      bu,bv,tensorHom_id,tensorHom_id] at m
    exact m)
  obtain ⟨g,hg,eg⟩ := second z hk (by
    have m := (a ▷ J.A) ≫= e
    rw [whiskerRight_comp_tensorHom_assoc,whiskerRight_comp_tensorHom_assoc,
      ar,as',id_tensorHom,id_tensorHom] at m
    let : Epi (p.f ▷ J.A) := (w.map (tensorRight J.A)).epi
    apply (cancel_epi (p.f ▷ J.A)).mp
    rw [← whisker_exchange_assoc,← whisker_exchange_assoc,ek,m])
  exact ⟨g,hg,by rw [MonoidalCategory.tensorHom_def,assoc,eg,ek]⟩

variable {X Y U V : C}

theorem generators {r s : T.free.obj U ⟶ T.free.obj X} {p : T.free.obj X ⟶ H}
    {u v : T.free.obj V ⟶ T.free.obj Y} {t : T.free.obj Y ⟶ B}
    (w : ReflexiveQuotient r.f s.f p.f) (z : ReflexiveQuotient u.f v.f t.f)
    (f : X ⊗ Y ⟶ D.A)
    (e : ((T.η.app U ≫ r.f) ⊗ₘ (T.η.app V ≫ u.f)) ≫ μ T.toFunctor X Y ≫ (extend D f).f =
      ((T.η.app U ≫ s.f) ⊗ₘ (T.η.app V ≫ v.f)) ≫ μ T.toFunctor X Y ≫ (extend D f).f) :
    ∃ g, Bilin H B D g ∧ ((T.η.app X ≫ p.f) ⊗ₘ (T.η.app Y ≫ t.f)) ≫ g = f := by
  have h := (free_bilin T X Y).post (extend D f)
  obtain ⟨g,hg,eg⟩ := both w z h (by
    apply Bilin.free_ext (h.pre r u) (h.pre s v)
    erw [tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc]
    exact e)
  refine ⟨g,hg,?_⟩
  erw [← tensorHom_comp_tensorHom,assoc,eg,← assoc,IsMonoidalMonad.unit_tensor,gen]

end CatLib.MonoidalEM
