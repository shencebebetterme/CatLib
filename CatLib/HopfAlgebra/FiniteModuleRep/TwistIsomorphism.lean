/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:56:49 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistGauge
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistMonoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEvaluation
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Isomorphisms of twisted forgetful functors (EGNO 5.14.4) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v

/-- A fiber functor on a fixed category. Its comparison maps are part of the data. -/
structure FiberFunctor (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] where
  F : C ⥤ ModuleCat.{u} k
  [monoidal : F.Monoidal]
  fiber : IsFiberFunctor k F

namespace FiberFunctor
attribute [instance] monoidal
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C]

/-- The source is fixed. Only monoidal natural isomorphisms are allowed. -/
instance : Setoid (FiberFunctor k C) where
  r P R := ∃ e : P.F ≅ R.F, e.hom.IsMonoidal
  iseqv := by
    constructor
    · exact fun P => ⟨Iso.refl P.F, inferInstanceAs (NatTrans.IsMonoidal (𝟙 P.F))⟩
    · rintro P R ⟨e, he⟩
      exact ⟨e.symm, inferInstanceAs e.inv.IsMonoidal⟩
    · rintro P R T ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e ≪≫ f, inferInstanceAs (e.hom ≫ f.hom).IsMonoidal⟩

/-- Fiber functors on a fixed category, up to monoidal natural isomorphism. -/
abbrev Classes (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] := Quotient (inferInstance : Setoid (FiberFunctor k C))

end FiberFunctor

namespace BialgebraTwist

open FiniteModuleRep Coalgebra
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
    (J K : BialgebraTwist k H)

/-- The functor (Forget, J) of §5.14. -/
def fiber : FiberFunctor k (FiniteModuleRep k H) where
  F := forget k H
  monoidal := twistMonoidal k H J.val J.property
  fiber := twist_isFiberFunctor k H J.val J.property

variable [FiniteDimensional k H]

/-- Natural automorphisms of Forget are exactly the actions of units of H. -/
def actionAut (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] : Hˣ ≃* Aut (forget k H) :=
  (Units.mapEquiv (endAlgEquivOfLarge k H).toMulEquiv).trans (Aut.unitsEndEquivAut _)

theorem actionAut_app (v : Hˣ) (X : FiniteModuleRep k H) :
    ((actionAut k H v).asIso.hom.app X).hom = X.ρ v.val :=
  LinearMap.ext (endAlgEquivOfLarge_apply k H v.val X)

/-- The same vector-space automorphism between two choices of tensor comparison. -/
def isoOfUnit (v : Hˣ) : J.fiber.F ≅ K.fiber.F := (actionAut k H v).asIso

/-- The tensor square of a monoidal natural transformation, expressed on H ⊗ H. -/
theorem tensor_iff (v : Hˣ) (X Y : FiniteModuleRep k H) :
    let e := (J.isoOfUnit K v).hom
    μ J.fiber.F X Y ≫ e.app (X ⊗ Y) = (e.app X ⊗ₘ e.app Y) ≫ μ K.fiber.F X Y ↔
    X.tensorAction Y (comul (R := k) v.val * J.val.val) =
      X.tensorAction Y (K.val.val * (v.val ⊗ₜ[k] v.val)) := by
  dsimp only
  rw [map_mul, map_mul, tensorAction_tmul]
  rw [ModuleCat.hom_ext_iff]
  change ((actionAut k H v).asIso.hom.app (FiniteModuleRep.tensor X Y)).hom ∘ₗ
      X.tensorAction Y J.val.val =
    X.tensorAction Y K.val.val ∘ₗ TensorProduct.map ((actionAut k H v).asIso.hom.app X).hom
      ((actionAut k H v).asIso.hom.app Y).hom ↔ _
  rw [actionAut_app, actionAut_app, actionAut_app, tensor_ρ]
  rfl

theorem isMonoidal_iff (v : Hˣ) : (J.isoOfUnit K v).hom.IsMonoidal ↔ J.GaugeBy K v := by
  constructor
  · intro h
    exact tensorAction_ext k H fun X Y => (J.tensor_iff K v X Y).mp (h.tensor X Y)
  · intro h
    constructor
    · apply ModuleCat.hom_ext
      change ((actionAut k H v).asIso.hom.app (unit k H)).hom ∘ₗ LinearMap.id =
        (LinearMap.id : k →ₗ[k] k)
      rw [actionAut_app]
      refine LinearMap.ext fun (x : k) => ?_
      change counit (R := k) v.val * x = x
      rw [h.counit_eq_one, one_mul]
    · exact fun X Y => (J.tensor_iff K v X Y).mpr (congrArg (X.tensorAction Y) h)

/-- No additional identifications arise from allowing arbitrary natural isomorphisms. -/
theorem fiber_iso_iff : J.fiber ≈ K.fiber ↔ J.GaugeEquivalent K := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨v, hv⟩ := (actionAut k H).surjective (Aut.of e)
    have hi : J.isoOfUnit K v = e := congrArg Aut.asIso hv
    exact ⟨v, (J.isMonoidal_iff K v).mp (by rw [hi]; exact he)⟩
  · rintro ⟨v, hv⟩
    exact ⟨J.isoOfUnit K v, (J.isMonoidal_iff K v).mpr hv⟩

end BialgebraTwist
end CatLib
