/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:37:06 +08:00
-/
module

public import CatLib.FusionCategory.Morita.NonzeroProduct
public import CatLib.TensorCategory.Module.BalancedGeneratorsDescent

/-! # Schur's lemma on iterated balanced products

On an invertible bimodule, a family of endomorphisms compatible with all
generating arrows and the outer left action acts by a common scalar.
First descend to an actual module endomorphism of `𝟭 M`. Invertibility
identifies its endomorphism algebra with `End(𝟙_D) ≃ k`, even over a
non-algebraically-closed field.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2 and the construction of the fourth obstruction in §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u v

namespace BalancedGenerators.IsDense
variable {k : Type*} [Field k] {C D I : Type*} {M : Type u}
    [Category* C] [Category* D] [Category.{v} M] [MonoidalCategory C] [MonoidalCategory D]
    [Abelian M] [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    {J : BalancedGenerators C D I M} (hJ : J.IsDense k)
include hJ

/-- An endomorphism on the generators commuting with the generating arrows
and the left action extends to a module endomorphism of `𝟭 M`. -/
theorem exists_module_end (left : ∀ X : C, rightExactLinear k M M (actionLeft M X))
    (a : ∀ i, J.obj i ⟶ J.obj i)
    (nat : ∀ i j f, J.arrow i j f → f ≫ a j = a i ≫ f)
    (act : ∀ X i, (J.leftIso X i).hom ≫ a (J.left X i) =
      X ⊴ₗ a i ≫ (J.leftIso X i).hom) :
    ∃ t : ModuleFunctor.id C M ⟶ ModuleFunctor.id C M, ∀ i, t.hom.app (J.obj i) = a i := by
  have h : rightExactLinear k M M (𝟭 M) := ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 M)),
    inferInstance⟩
  obtain ⟨s,hs⟩ := hJ.lift h h a nat
  refine ⟨⟨s, ?_⟩,hs⟩
  intro X m
  have eq : Functor.whiskerLeft (actionLeft M X) s = Functor.whiskerRight s (actionLeft M X) := by
    apply hJ.ext (left X) (left X)
    intro i
    change s.app (X ⊙ₗ J.obj i) = X ⊴ₗ s.app (J.obj i)
    apply (cancel_mono (J.leftIso X i).hom).mp
    have w : (J.leftIso X i).hom ≫ s.app (J.obj (J.left X i)) =
        s.app (X ⊙ₗ J.obj i) ≫ (J.leftIso X i).hom := s.naturality _
    rw [← w, hs, hs]
    exact act X i
  change 𝟙 _ ≫ s.app (X ⊙ₗ m) = X ⊴ₗ s.app m ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact NatTrans.congr_app eq m

end BalancedGenerators.IsDense

variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule

/-- A module endomorphism of the identity on an invertible bimodule is
scalar. Its scalar comes from `End(𝟙_D)`, without a splitting assumption. -/
theorem FiniteSemisimpleBimoduleCategory.HasInverse.id_end_scalar (hM : M.HasInverse)
    (t : ModuleFunctor.id C M.carrier ⟶ ModuleFunctor.id C M.carrier) :
    ∃ r : k, ∀ m, t.hom.app m = r • 𝟙 m := by
  obtain ⟨_,⟨p⟩⟩ := hM
  let a : End (𝟙_ (DualModuleCategory C M.carrier k)) := .of (ObjectProperty.homMk t).mop
  obtain ⟨r,hr⟩ := p.dualUnitScalars.surjective a
  exact ⟨r,fun m => congrArg (fun f : End (𝟙_ (DualModuleCategory C M.carrier k)) =>
    f.asHom.unmop.hom.hom.app m) hr.symm⟩

namespace BalancedGenerators.IsDense
variable {I : Type*} {J : BalancedGenerators C D I M.carrier} (hJ : J.IsDense k)
include hJ

/-- Schur's lemma on generators. Balancing and the outer left-action square
suffice to force `a(i) = r • 𝟙 (J i)` simultaneously for all pure tensors. -/
theorem end_scalar (hM : M.HasInverse)
    (a : ∀ i, J.obj i ⟶ J.obj i)
    (nat : ∀ i j f, J.arrow i j f → f ≫ a j = a i ≫ f)
    (act : ∀ X i, (J.leftIso X i).hom ≫ a (J.left X i) =
      X ⊴ₗ a i ≫ (J.leftIso X i).hom) :
    ∃ r : k, ∀ i, a i = r • 𝟙 (J.obj i) := by
  obtain ⟨t,ht⟩ := hJ.exists_module_end M.leftBy a nat act
  obtain ⟨r,hr⟩ := hM.id_end_scalar t
  exact ⟨r, fun i => (ht i).symm.trans (hr _)⟩

end BalancedGenerators.IsDense
end CatLib
