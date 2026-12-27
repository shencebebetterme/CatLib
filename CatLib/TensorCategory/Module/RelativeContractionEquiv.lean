/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:17:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeContraction
public import CatLib.TensorCategory.Module.RelativeDeligneHom
public import CatLib.TensorCategory.Module.RelativeDeligneEvaluation
public import CatLib.TensorCategory.Module.InternalHomExactness
public import CatLib.TensorCategory.Module.InternalGenerator

/-! # The canonical Hom formula on pure relative tensors

The exterior Hom formula supplies equality of dimensions. For a projective
second input, balanced descent gives surjectivity of the actual contraction.
Precomposition by a projective cover then detects injectivity in general.

See Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, Theorem 3.3, and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open ModuleInternalHom BalancedBifunctor
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe v z

section
variable {C M N P : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [Category* P] [MonoidalRightAction C M] [MonoidalLeftAction C N]
  {m p : M} {n q r : N} {X Y : C}

theorem BalancedBifunctor.contract_precompose (B : BalancedBifunctor C M N P)
    (a : ModuleInternalHom C n r X) (b : ModuleInternalHom C q r Y)
    (g : n ⟶ q) (f : m ⟶ p ⊙ᵣ Y) :
    B.contract X (f ≫ p ⊴ᵣ ModuleInternalHom.precompose a b g) a.eval =
      (B.second m).map g ≫ B.contract Y f b.eval := by
  have h : ModuleInternalHom.precompose a b g ⊵ₗ n ≫ a.eval = Y ⊴ₗ g ≫ b.eval :=
    (a.homEquiv_eq _).symm.trans (a.homEquiv.apply_symm_apply _)
  have w : (B.second m).map g ≫ (B.first q).map f =
      (B.first n).map f ≫ (B.second (p ⊙ᵣ Y)).map g :=
    by simp [first, second, ← CategoryTheory.Functor.map_comp]
  rw [B.contract_dinatural, h]
  change (B.first n).map f ≫ _ ≫ (B.second p).map (_ ≫ _) =
    _ ≫ (B.first q).map f ≫ _ ≫ _
  rw [← assoc ((B.second m).map g), w, assoc]
  erw [B.balance_second_assoc, (B.second p).map_comp]
  rfl

theorem ModuleInternalHom.mono_precompose [Abelian N] [RigidCategory C]
    (a : ModuleInternalHom C n r X) (b : ModuleInternalHom C q r Y) (g : n ⟶ q) [Epi g] :
    Mono (ModuleInternalHom.precompose a b g) where
  right_cancellation {Z} x y h := by
    let := (actionLeft_exact (M := N) Z).2
    apply (actingHomEquiv b Z).injective
    apply (cancel_epi ((actionLeft N Z).map g)).mp
    exact (homEquiv_precompose a b g x).symm.trans
      ((congrArg _ h).trans (homEquiv_precompose a b g y))

end

namespace RelativeDeligneTensorProduct
variable {k : Type*} [Field k] {C : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M N P : Type (max v z)} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)
    (m p : M) {n q : N} {Y : C}

local notation "B" => T.tensor.obj

omit [FiniteAbelianCategory k N] in
theorem contract_injective_iff_surjective (b : ModuleInternalHom C n q Y) :
    Function.Injective (fun f : m ⟶ p ⊙ᵣ Y => (B).contract Y f b.eval) ↔
      Function.Surjective (fun f : m ⟶ p ⊙ᵣ Y => (B).contract Y f b.eval) := by
  obtain ⟨X, ⟨a⟩⟩ := exists_rep (C := Cᴹᵒᵖ) k m p
  let e := (rightHomActLinearEquiv k (X := X.unmop) a Y).trans
    (T.exteriorHomLinearEquiv (X := X.unmop) a b).symm
  let l := contractLinear T.tensor m p Y b.eval
  change Function.Injective l ↔ Function.Surjective l
  let := Module.Finite.of_surjective e.toLinearMap e.surjective
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem contract_surjective_of_projective [Projective n] (b : ModuleInternalHom C n q Y) :
    Function.Surjective (fun f : m ⟶ p ⊙ᵣ Y => (B).contract Y f b.eval) := by
  choose H ht using fun r : N => exists_rep (C := C) k n r
  let t := fun r => (ht r).some
  have reg : rightExactBalanced C M C M k (regularTensor C M) := by
    apply rightExact_regularTensor
    · intro X
      exact ⟨(actionLeft_exact (mop X)).2, inferInstanceAs ((actionLeft M (mop X)).Linear k)⟩
    · intro x
      exact ⟨comp_preservesFiniteColimits (mopEquiv C).functor (actionRight Cᴹᵒᵖ x),
        inferInstanceAs ((mopFunctor C ⋙ actionRight Cᴹᵒᵖ x).Linear k)⟩
  have w : rightExactBalanced C M N M k (homPair (M := M) t) :=
    pullLeft_rightExact (moduleFunctor t) k
      ⟨preservesFiniteColimits_of_projective t,target_linear t k⟩ ⟨_,reg⟩
  let := T.universal M
  let := T.universal P
  intro f
  obtain ⟨a, rfl⟩ := contraction_of_universal t T.tensor w inferInstance inferInstance m p q f
  obtain ⟨l, hl⟩ := b.homEquiv.surjective (t q).eval
  refine ⟨a ≫ p ⊴ᵣ l, ?_⟩
  dsimp only
  rw [(B).contract_dinatural]
  exact congrArg ((B).contract _ a) ((b.homEquiv_eq l).symm.trans hl)

/-- The dimension formula is realized by the canonical contraction. -/
theorem contract_bijective (b : ModuleInternalHom C n q Y) :
    Function.Bijective (fun f : m ⟶ p ⊙ᵣ Y => (B).contract Y f b.eval) := by
  suffices r : Function.Injective (fun f : m ⟶ p ⊙ᵣ Y => (B).contract Y f b.eval)
    from ⟨r, (T.contract_injective_iff_surjective m p b).mp r⟩
  obtain ⟨X, ⟨a⟩⟩ := exists_rep (C := C) k (Projective.over n) q
  let l := ModuleInternalHom.precompose a b (Projective.π n)
  let : Mono l := mono_precompose a b _
  let : PreservesFiniteLimits (actionRight Cᴹᵒᵖ p) :=
    LinearModuleCategory.leftExact_right (k := k) (C := Cᴹᵒᵖ) p
  let : Mono (p ⊴ᵣ l) := (actionRight Cᴹᵒᵖ p).map_mono ((mopEquiv C).functor.map l)
  intro f g e
  apply (cancel_mono (p ⊴ᵣ l)).mp
  apply (T.contract_injective_iff_surjective m p a).mpr
    (T.contract_surjective_of_projective m p a)
  exact ((B).contract_precompose a b _ f).trans
    ((congrArg (_ ≫ ·) e).trans ((B).contract_precompose a b _ g).symm)

/-- Every relative product has the same evaluation formula, independently
of the algebra presentation used to construct it. -/
def evaluations : (B).Evaluations := by
  choose H ht using fun n q : N => exists_rep (C := C) k n q
  let h := fun n q => (ht n q).some
  refine ⟨H, fun n q => (h n q).eval, ?_, fun x y n q => T.contract_bijective x y (h n q)⟩
  intro n q X f
  obtain ⟨a, rfl⟩ := (h n q).homEquiv.surjective f
  exact ⟨a, ((h n q).homEquiv_eq a).symm⟩

end RelativeDeligneTensorProduct
end CatLib
