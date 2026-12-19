/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:44:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Bilinear
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.ReflexiveAlgebras

/-! # The tensor product representing bilinear algebra maps -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable (A B : T.Algebra)

def top : T.free.obj (T.obj A.A ⊗ T.obj B.A) ⟶ T.free.obj (A.A ⊗ B.A) :=
  T.free.map (A.a ⊗ₘ B.a)

def bot : T.free.obj (T.obj A.A ⊗ T.obj B.A) ⟶ T.free.obj (A.A ⊗ B.A) :=
  extend _ (μ T.toFunctor A.A B.A)

omit [IsMonoidalMonad T] in
@[reassoc] theorem gen_top :
    T.η.app _ ≫ (top A B).f = (A.a ⊗ₘ B.a) ≫ T.η.app _ :=
  gen_free _

@[reassoc] theorem gen_bot :
    T.η.app _ ≫ (bot A B).f = μ T.toFunctor A.A B.A :=
  gen (T.free.obj _) _

instance reflexive : IsReflexivePair (top A B) (bot A B) := by
  apply IsReflexivePair.mk' (T.free.map (T.η.app A.A ⊗ₘ T.η.app B.A))
  · apply free_ext
    erw [Monad.Algebra.comp_f,gen_free_assoc,gen_top,tensorHom_comp_tensorHom_assoc,
      A.unit,B.unit,id_tensorHom_id,id_comp,Monad.Algebra.id_f,comp_id]
    rfl
  · apply free_ext
    erw [Monad.Algebra.comp_f,gen_free_assoc,gen_bot,IsMonoidalMonad.unit_tensor,
      Monad.Algebra.id_f,comp_id]
    rfl

variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves

def prod : T.Algebra := coequalizer (top A B) (bot A B)

def π : T.free.obj (A.A ⊗ B.A) ⟶ prod A B := coequalizer.π _ _

theorem presentation : ReflexiveQuotient (top A B).f (bot A B).f (π A B).f :=
  underlying (ReflexiveQuotient.chosen _ _)

def q : A.A ⊗ B.A ⟶ (prod A B).A := T.η.app _ ≫ (π A B).f

theorem extend_q : T.map (q A B) ≫ (prod A B).a = (π A B).f := by
  unfold q
  rw [T.map_comp,assoc,(π A B).h]
  exact T.right_unit_assoc _ _

theorem universal : Bilin A B (prod A B) (q A B) := by
  unfold Bilin
  rw [extend_q]
  have e := T.η.app _ ≫= (presentation A B).condition
  rw [gen_top_assoc,gen_bot_assoc] at e
  exact e

variable {A B} {D : T.Algebra} {f : A.A ⊗ B.A ⟶ D.A}

def desc (h : Bilin A B D f) : prod A B ⟶ D :=
  coequalizer.desc (extend D f) (by
    apply free_ext
    rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,gen_top_assoc,gen_bot_assoc,gen]
    exact h)

@[reassoc] theorem fac (h : Bilin A B D f) : q A B ≫ (desc h).f = f := by
  have w : π A B ≫ desc h = extend D f := coequalizer.π_desc _ _
  rw [q,assoc,← Monad.Algebra.comp_f,w,gen]

theorem hom_ext {f g : prod A B ⟶ D} (e : q A B ≫ f.f = q A B ≫ g.f) : f = g := by
  have h : Epi (π A B) := (ReflexiveQuotient.chosen (top A B) (bot A B)).epi
  apply (cancel_epi (π A B)).mp
  apply free_ext
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,← assoc,← assoc]
  exact e

def times {E : T.Algebra} (u : A ⟶ D) (v : B ⟶ E) : prod A B ⟶ prod D E :=
  desc ((universal D E).pre u v)

@[reassoc] theorem natural {E : T.Algebra} (u : A ⟶ D) (v : B ⟶ E) :
    q A B ≫ (times u v).f = (u.f ⊗ₘ v.f) ≫ q D E :=
  fac _

end CatLib.MonoidalEM
