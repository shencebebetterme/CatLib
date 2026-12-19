/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:05:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Projection

/-! # The balanced coequalizer underlying the bilinear product -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
omit [MonoidalCategory C]
variable {X Y U V Z : C} {r s : X ⟶ Y} {t : Y ⟶ Z} {f g : U ⟶ V} {p : V ⟶ Z}

theorem transfer (w : ReflexiveQuotient r s t) (a : U ⟶ X) (b : V ⟶ Y) [IsIso a] [IsIso b]
    (hr : a ≫ r = f ≫ b) (hs : a ≫ s = g ≫ b) (ht : b ≫ t = p) :
    ReflexiveQuotient f g p := by
  subst p
  let := w.pair
  obtain ⟨d,dr,ds⟩ := IsReflexivePair.common_section r s
  have e : f ≫ b ≫ t = g ≫ b ≫ t := by
    rw [← assoc,← hr,assoc,w.condition,← assoc,hs,assoc]
  refine ⟨IsReflexivePair.mk' (b ≫ d ≫ inv a) ?_ ?_,e,
    ⟨Cofork.IsColimit.mk' _ fun c => ?_⟩⟩
  · apply (cancel_mono b).mp
    rw [assoc,assoc,assoc,← hr,IsIso.inv_hom_id_assoc,dr,comp_id,id_comp]
  · apply (cancel_mono b).mp
    rw [assoc,assoc,assoc,← hs,IsIso.inv_hom_id_assoc,ds,comp_id,id_comp]
  · have h : r ≫ inv b ≫ c.π = s ≫ inv b ≫ c.π := by
      apply (cancel_epi a).mp
      rw [← assoc,hr,← assoc a,hs,assoc,assoc,IsIso.hom_inv_id_assoc,c.condition]
    refine ⟨w.desc _ h,?_,?_⟩
    · change (b ≫ t) ≫ _ = _
      rw [assoc,w.fac,IsIso.hom_inv_id_assoc]
    · intro m em
      change (b ≫ t) ≫ m = c.π at em
      let := w.epi
      apply (cancel_epi (b ≫ t)).mp
      rw [em,assoc,w.fac,IsIso.hom_inv_id_assoc]

end

variable {T : Monad C} [IsMonoidalMonad T]
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right


def exchange (T : Monad C) [IsMonoidalMonad T] [InvertibleStrength T] (X Y : C) :
    T.obj X ⊗ Y ⟶ X ⊗ T.obj Y :=
  ((T.obj X ◁ T.η.app Y) ≫ μ T.toFunctor X Y) ≫
    inv ((T.η.app X ▷ T.obj Y) ≫ μ T.toFunctor X Y)

variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

attribute [local instance] left_iso right_iso

variable (X : C) (A B : T.Algebra)

omit [Polyad.TensorExact C] in
theorem exchange_map (Y : C) :
    exchange T X Y ≫ leftMap X (T.free.obj Y) = rightMap Y (T.free.obj X) := by
  let : IsIso (freeIso T X Y).hom.f := T.forget.map_isIso (freeIso T X Y).hom
  apply (cancel_mono (freeIso T X Y).hom.f).mp
  unfold leftMap rightMap
  rw [assoc,assoc,assoc,freeIso_eq]
  unfold exchange
  erw [assoc,IsIso.inv_hom_id,comp_id]
  rfl

omit [Polyad.TensorExact C] in
theorem exchange_q :
    exchange T X B.A ≫ (X ◁ B.a) ≫ leftMap X B = q (T.free.obj X) B := by
  have h := leftMap_nat X (Monad.FreeCoequalizer.π B)
  erw [← h,← assoc,exchange_map]
  unfold rightMap
  erw [assoc,second_nat,← whiskerLeft_comp_assoc,Monad.FreeCoequalizer.π_f,B.unit,
    whiskerLeft_id,id_comp]


/-- In the original category, the quotient is already the coequalizer
of the two actions with a single copy of the monad. -/
theorem balanced :
    ReflexiveQuotient (A.a ▷ B.A) (exchange T A.A B.A ≫ A.A ◁ B.a) (q A B) := by
  refine transfer (underlying (first_exact (algebra_beck A) B))
    (leftMap (T.obj A.A) B) (leftMap A.A B) ?_ ?_ ?_
  · unfold leftMap
    erw [assoc,first_nat,← comp_whiskerRight_assoc,Monad.FreeCoequalizer.topMap_f,
      ← T.η.naturality A.a,comp_whiskerRight_assoc]
    rfl
  · rw [assoc,exchange_q]
    unfold leftMap
    erw [assoc,first_nat,← comp_whiskerRight_assoc,Monad.FreeCoequalizer.bottomMap_f,
      T.left_unit,id_whiskerRight,id_comp]
  · unfold leftMap
    erw [assoc,first_nat,← comp_whiskerRight_assoc,Monad.FreeCoequalizer.π_f,
      A.unit,id_whiskerRight,id_comp]


omit [InvertibleStrength T] [Polyad.TensorExact C] [HasReflexiveCoequalizers C]
  [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem tensor_factor (T : Monad C) [IsMonoidalMonad T] (X Y : C) :
    ((T.η.app (T.obj X) ▷ T.obj Y) ≫ μ T.toFunctor (T.obj X) Y) ≫
      T.map ((T.obj X ◁ T.η.app Y) ≫ μ T.toFunctor X Y) ≫ T.μ.app (X ⊗ Y) =
        μ T.toFunctor X Y := by
  rw [assoc,T.map_comp,assoc,← μ_natural_right_assoc,IsMonoidalMonad.mul_tensor,
    whiskerLeft_comp_tensorHom_assoc,whiskerRight_comp_tensorHom_assoc]
  erw [T.left_unit,T.right_unit,id_tensorHom_id,id_comp]

end CatLib.MonoidalEM
