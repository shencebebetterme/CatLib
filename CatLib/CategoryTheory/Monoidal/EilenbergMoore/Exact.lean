/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:48:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Triple

/-! # Exactness in each variable of the bilinear tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
set_option backward.isDefEq.respectTransparency false

variable {A B D E H J : T.Algebra}

section
omit [Polyad.TensorExact C]

theorem times_id (A B : T.Algebra) : times (𝟙 A) (𝟙 B) = 𝟙 (prod A B) := by
  apply hom_ext
  rw [natural,Monad.Algebra.id_f,Monad.Algebra.id_f,Monad.Algebra.id_f,
    id_tensorHom_id,id_comp,comp_id]

theorem times_comp (a : A ⟶ D) (b : B ⟶ E) (c : D ⟶ H) (d : E ⟶ J) :
    times a b ≫ times c d = times (a ≫ c) (b ≫ d) := by
  apply hom_ext
  rw [Monad.Algebra.comp_f,natural_assoc,natural,natural,tensorHom_comp_tensorHom_assoc,
    Monad.Algebra.comp_f,Monad.Algebra.comp_f]

@[reassoc] theorem first_nat (a : A ⟶ D) (B : T.Algebra) :
    q A B ≫ (times a (𝟙 B)).f = (a.f ▷ B.A) ≫ q D B := by
  rw [natural,Monad.Algebra.id_f,tensorHom_id]

@[reassoc] theorem second_nat (A : T.Algebra) (b : B ⟶ E) :
    q A B ≫ (times (𝟙 A) b).f = (A.A ◁ b.f) ≫ q A E := by
  rw [natural,Monad.Algebra.id_f,id_tensorHom]

end

variable {r s : E ⟶ A} {p : A ⟶ H}

theorem first_exact (w : ReflexiveQuotient r s p) (B : T.Algebra) :
    ReflexiveQuotient (times r (𝟙 B)) (times s (𝟙 B)) (times p (𝟙 B)) := by
  let := w.pair
  obtain ⟨a,ar,as'⟩ := IsReflexivePair.common_section r s
  have e : times r (𝟙 B) ≫ times p (𝟙 B) = times s (𝟙 B) ≫ times p (𝟙 B) := by
    rw [times_comp,times_comp,w.condition]
  refine ⟨IsReflexivePair.mk' (times a (𝟙 B)) (by rw [times_comp,ar,id_comp,times_id])
    (by rw [times_comp,as',id_comp,times_id]), e, ⟨Cofork.IsColimit.mk' _ fun c => ?_⟩⟩
  have eq : (r.f ▷ B.A) ≫ q A B ≫ c.π.f = (s.f ▷ B.A) ≫ q A B ≫ c.π.f := by
    rw [← first_nat_assoc,← first_nat_assoc,← Monad.Algebra.comp_f,← Monad.Algebra.comp_f,c.condition]
  have d := first (underlying w) ((universal _ _).post c.π) eq
  have hg := d.choose_spec.1
  have eg := d.choose_spec.2
  refine ⟨desc hg, hom_ext ?_,?_⟩
  · erw [Monad.Algebra.comp_f,first_nat_assoc,fac,eg]
  · intro m em
    apply hom_ext
    let : Epi (p.f ▷ B.A) := ((underlying w).map (tensorRight B.A)).epi
    apply (cancel_epi (p.f ▷ B.A)).mp
    erw [fac,eg,← first_nat_assoc,← Monad.Algebra.comp_f,em]

theorem second_exact (w : ReflexiveQuotient r s p) (B : T.Algebra) :
    ReflexiveQuotient (times (𝟙 B) r) (times (𝟙 B) s) (times (𝟙 B) p) := by
  let := w.pair
  obtain ⟨a,ar,as'⟩ := IsReflexivePair.common_section r s
  have e : times (𝟙 B) r ≫ times (𝟙 B) p = times (𝟙 B) s ≫ times (𝟙 B) p := by
    rw [times_comp,times_comp,w.condition]
  refine ⟨IsReflexivePair.mk' (times (𝟙 B) a) (by rw [times_comp,ar,id_comp,times_id])
    (by rw [times_comp,as',id_comp,times_id]), e, ⟨Cofork.IsColimit.mk' _ fun c => ?_⟩⟩
  have eq : (B.A ◁ r.f) ≫ q B A ≫ c.π.f = (B.A ◁ s.f) ≫ q B A ≫ c.π.f := by
    rw [← second_nat_assoc,← second_nat_assoc,← Monad.Algebra.comp_f,← Monad.Algebra.comp_f,c.condition]
  have d := second (underlying w) ((universal _ _).post c.π) eq
  have hg := d.choose_spec.1
  have eg := d.choose_spec.2
  refine ⟨desc hg, hom_ext ?_,?_⟩
  · erw [Monad.Algebra.comp_f,second_nat_assoc,fac,eg]
  · intro m em
    apply hom_ext
    let : Epi (B.A ◁ p.f) := ((underlying w).map (tensorLeft B.A)).epi
    apply (cancel_epi (B.A ◁ p.f)).mp
    erw [fac,eg,← second_nat_assoc,← Monad.Algebra.comp_f,em]

end CatLib.MonoidalEM
