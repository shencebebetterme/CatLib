/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:37:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DualYoneda

/-! # Finite duality by representability on a projective generator -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
set_option backward.isDefEq.respectTransparency false
namespace FiniteVectorDual

variable [FiniteAbelianCategory k C]

/-- A natural representation of all the dual vector spaces F(X)*. -/
theorem represent_dual (F : FiniteVectorDual k C) :
    ∃ (Z : C) (e : ∀ X : C, (X ⟶ Z) ≃ₗ[k] Module.Dual k (F.obj.obj.obj X)),
      ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj.obj.obj X),
        e X (f ≫ g) x = e Y g ((F.obj.obj.map f).hom x) := by
  let V := F.obj.obj
  let : PreservesFiniteColimits V := F.obj.property.1
  let : V.Linear k := F.obj.property.2
  let : V.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.obj.property.1
  obtain ⟨P,hP,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let : FiniteDimensional k (V.obj P) := F.property P
  let K := ModuleCat.of k k
  let l (X : C) : (V.obj X ⟶ K) ≃ₗ[k] Module.Dual k (V.obj X) := ModuleCat.homLinearEquiv
  let : FiniteDimensional k (V.obj P ⟶ K) :=
    Module.Finite.of_surjective (l P).symm.toLinearMap (l P).symm.surjective
  obtain ⟨Z,⟨rep⟩⟩ := FiniteRightAdjoint.representable_of_separator k V P sep K
  let t : V.obj Z ⟶ K := rep.homEquiv (𝟙 Z)
  have bij (X : C) : Function.Bijective (FiniteRightAdjoint.evaluate k V t X) := by
    have eq : ⇑(FiniteRightAdjoint.evaluate k V t X) = ⇑(rep.homEquiv (X := X)) := by
      funext g
      exact (rep.homEquiv_comp g (𝟙 Z)).symm.trans (congrArg rep.homEquiv (Category.comp_id g))
    rw [eq]
    exact Equiv.bijective _
  refine ⟨Z,fun X => (LinearEquiv.ofBijective _ (bij X)).trans (l X),?_⟩
  intro X Y f g x
  change t.hom ((V.map (f ≫ g)).hom x) = t.hom ((V.map g).hom ((V.map f).hom x))
  rw [V.map_comp]
  rfl

/-- Every finite vector dual object is the dual of a representable.
The representing object need not be projective. -/
theorem represent (F : FiniteVectorDual k C) :
    ∃ Z : C, Nonempty (F.obj.obj ≅ probe k Z) := by
  obtain ⟨Z,e,nat⟩ := represent_dual F
  let V := F.obj.obj
  let (X : C) : FiniteDimensional k (V.obj X) := F.property X
  let E (X : C) := (Module.evalEquiv k (V.obj X)).trans (e X).dualMap
  refine ⟨Z,⟨NatIso.ofComponents (fun X => (E X).toModuleIso) ?_⟩⟩
  intro X Y f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro g
  exact (nat f g x).symm

end FiniteVectorDual
end CatLib
