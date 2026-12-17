/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:17:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualDensity

/-! # Detecting monomorphisms by module endofunctor evaluation

Tensoring on the right with `R_t(n) = H(n) ⊙ t` turns a monomorphism
`f : P → Q` into a test for `f_t`. If `𝟙` is a summand of some `H(s)`,
the tests `t ↦ R_t` see every map in the module category.
-/
@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ t : M, PreservesFiniteColimits (actionRight C t)] [∀ t : M, (actionRight C t).Linear k]
  (H : RightExactModuleFunctor C M C k)
local notation "D" => DualModuleCategory C M k

omit [Abelian C] [Abelian M] [∀ t : M, PreservesFiniteColimits (actionRight C t)] in
/-- If `𝟙 ↪ A` splits, then the action of `A` on morphisms is faithful. -/
theorem faithful_action_of_unit_retract {A : C} (p : Retract (𝟙_ C) A) :
    (actionLeft M A).Faithful where
  map_injective {m n} f g h := by
    let : IsSplitMono p.i := IsSplitMono.mk' ⟨p.r, p.retract⟩
    let : Mono (p.i ⊵ₗ n) := inferInstanceAs (Mono ((actionRight C n).map p.i))
    have e : (𝟙_ C) ⊴ₗ f = (𝟙_ C) ⊴ₗ g := by
      apply (cancel_mono (p.i ⊵ₗ n)).mp
      rw [action_exchange, action_exchange]
      exact congrArg (p.i ⊵ₗ m ≫ ·) h
    apply (cancel_epi (λₗ[C] m).hom).mp
    rw [actionUnitIso_hom_naturality, actionUnitIso_hom_naturality, e]

/-- If the rank-one tests see the unit and tensoring by them preserves monos,
every monomorphism `f : P → Q` of module functors is componentwise monic. -/
theorem mono_app_of_rankOne {s : M} (p : Retract (𝟙_ C) (H.obj.toFunctor.obj s))
    {P Q : D} (f : P ⟶ Q) (t : M) [Mono (f ▷ rankOne H t)] : Mono (f.unmop.hom.hom.app t) where
  right_cancellation {n} g h eq := by
    let R := rankOne H t
    let z (v : n ⟶ P.unmop.obj.toFunctor.obj t) := rankOneMap H v ≫ rankOneLineator H P t
    have w : z g ≫ f ▷ R = z h ≫ f ▷ R := by
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext x
      let X := H.obj.toFunctor.obj x
      change (X ⊴ₗ g ≫ μₗ P.unmop.obj.toFunctor X t) ≫ f.unmop.hom.hom.app _ =
        (X ⊴ₗ h ≫ μₗ P.unmop.obj.toFunctor X t) ≫ f.unmop.hom.hom.app _
      rw [Category.assoc, Category.assoc, f.unmop.hom.comm X t, ← actionHomRight_comp_assoc,
        ← actionHomRight_comp_assoc, eq]
    have zz := congrArg (fun b => b.unmop.hom.hom.app s) ((cancel_mono (f ▷ R)).mp w)
    let A := H.obj.toFunctor.obj s
    change A ⊴ₗ g ≫ μₗ P.unmop.obj.toFunctor A t = A ⊴ₗ h ≫ μₗ P.unmop.obj.toFunctor A t at zz
    let := faithful_action_of_unit_retract (M := M) p
    exact (actionLeft M A).map_injective ((cancel_mono (μₗ P.unmop.obj.toFunctor A t)).mp zz)

end CatLib.DualModuleCategory
