/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:52:58 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.AlgebraAutomorphisms
public import CatLib.TensorCategory.ExactSequence.Centrality.Kernel

/-! # Forgetting the half-braiding on automorphisms of the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory RelativeCenter
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (b : F ⊣ R) [ProjectionFormula b]
local notation "A" => inducedUnitAlgebra b
local notation "Z" => inducedUnitAlgebra (Sigma.snd (liftRight b))

theorem central_morphism_iff (f : (Z).X ⟶ (Z).X) :
    IsMonHom f ↔ IsMonHom (M := (A).X) (N := (A).X) f.f := by
  have h : IsMonHom f ↔
      (MonObj.one (X := (Z).X)).f ≫ f.f = (MonObj.one (X := (Z).X)).f ∧
      (MonObj.mul (X := (Z).X)).f ≫ f.f = (f.f ⊗ₘ f.f) ≫ (MonObj.mul (X := (Z).X)).f := by
    constructor
    · intro _
      exact ⟨congrArg Center.Hom.f (IsMonHom.one_hom f),congrArg Center.Hom.f (IsMonHom.mul_hom f)⟩
    · intro r
      exact ⟨Center.ext _ _ r.1,Center.ext _ _ r.2⟩
  rw [h,lifted_one,lifted_mul]
  exact ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.one_hom,t.mul_hom⟩⟩

def forgetCentralEnd : End (Z) →* End (A) where
  toFun f := by
    let := (central_morphism_iff b f.asHom.hom).mp inferInstance
    exact End.of ⟨f.asHom.hom.f⟩
  map_mul' _ _ := rfl
  map_one' := rfl

theorem forgetCentralEnd_injective : Function.Injective (forgetCentralEnd b) :=
  fun _ _ h => End.ext (Mon.Hom.ext (Center.ext _ _ (congrArg (fun f => f.asHom.hom) h)))

end CatLib.TensorFunctor

namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory TensorFunctor RelativeCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

local notation "A" => inducedUnitAlgebra b
local notation "Z" => inducedUnitAlgebra (Sigma.snd (liftRight b))

/-- Corrected Lemma 5.12. The injection is into the character group. -/
def centralCharacters : Aut (Z) →* WithConv ((s.induced k).val →ₐ[k] k) :=
  ((Aut.unitsEndEquivAut _).trans (s.automorphismGroup k a b)).toMonoidHom.comp
    ((Units.map (forgetCentralEnd b)).comp (Aut.unitsEndEquivAut _).symm.toMonoidHom)

theorem centralCharacters_injective : Function.Injective (s.centralCharacters k a b) := by
  intro x y h
  apply (Aut.unitsEndEquivAut _).symm.injective
  apply Units.ext
  apply forgetCentralEnd_injective b
  exact congrArg Units.val (((Aut.unitsEndEquivAut _).trans (s.automorphismGroup k a b)).injective h)

include k in
theorem forgetCentralEnd_surjective
    (c : tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F)))) :
    Function.Surjective (forgetCentralEnd b) := by
  intro f
  obtain ⟨g,h⟩ := kernel_full k c c f.asHom.hom
  let : IsMonHom (M := (Z).X) (N := (Z).X) g := (central_morphism_iff b g).mpr (by
    rw [h]
    infer_instance)
  exact ⟨End.of ⟨g⟩,End.ext (Mon.Hom.ext h)⟩

/-- Corrected group identification of Proposition 5.15. -/
def centralGroup (c : tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F)))) :
    Aut (Z) ≃* WithConv ((s.induced k).val →ₐ[k] k) :=
  let m := MulEquiv.ofBijective (forgetCentralEnd b)
    ⟨forgetCentralEnd_injective b,forgetCentralEnd_surjective k b c⟩
  ((Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv m)).trans
    ((Aut.unitsEndEquivAut _).trans (s.automorphismGroup k a b))

end CatLib.TensorExactSequence
