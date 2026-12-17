/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:09:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompositionAdjunction

/-! # Restricting postcomposition equivalences to right-exact module functors -/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    (P : Type*) [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    (F : RightExactModuleFunctor C M N k) [F.obj.toFunctor.IsEquivalence]

/-- A linear module equivalence induces an equivalence on the target
variable of right-exact linear module functors. -/
theorem postcompose_isEquivalence : (postcompose P F).IsEquivalence := by
  let e : ModuleEquivalence C M N := { F.obj with }
  let : e.toFunctor.Linear k := F.property.2
  let E := ModuleFunctor.congrTarget (P := P) e
  let G : RightExactModuleFunctor C N M k :=
    ⟨e.inverse.toModuleFunctor, ModuleFunctor.inverse_rightExactLinear k e⟩
  let u : 𝟭 _ ≅ postcompose P F ⋙ postcompose P G :=
    NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (E.unitIso.app H.obj))
      (fun a => ObjectProperty.hom_ext _ (E.unitIso.hom.naturality a.hom))
  let v : postcompose P G ⋙ postcompose P F ≅ 𝟭 _ :=
    NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (E.counitIso.app H.obj))
      (fun a => ObjectProperty.hom_ext _ (E.counitIso.hom.naturality a.hom))
  exact (CategoryTheory.Equivalence.mk _ _ u v).isEquivalence_functor

end CatLib.RightExactModuleFunctor
