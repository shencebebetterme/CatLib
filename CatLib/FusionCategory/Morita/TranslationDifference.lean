/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:28:01 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CentralComparison
public import CatLib.FusionCategory.Morita.TranslationMonodromy

/-!
# The difference of two central comparisons

On an invertible bimodule two comparisons `Z · m ≅ m · F(Z)` differ by
a unique monoidal automorphism of the identity of `Z(C)`. This is descent
along the fully faithful left central action `J : Z(C) ⥤ Z(C*_M)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteSemisimpleBimoduleCategory.linearModule

/-- Compare two monoidal identifications with the same fully faithful tensor
functor. Their difference descends to `Aut⊗(𝟭 C)` on the source. -/
theorem TensorIdentityAut.existsUnique_of_fullyFaithful {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {J H : C ⥤ D} [J.Monoidal] [H.Monoidal]
    [J.Full] [J.Faithful] (a b : J ≅ H) [a.hom.IsMonoidal] [b.hom.IsMonoidal] :
    ∃! s : TensorIdentityAut C, ∀ Z, a.hom.app Z = J.map (s.app Z) ≫ b.hom.app Z := by
  let i := J.leftUnitor ≪≫ a ≪≫ b.symm ≪≫ J.leftUnitor.symm
  let : i.hom.IsMonoidal := inferInstanceAs
    (J.leftUnitor.hom ≫ a.hom ≫ b.inv ≫ J.leftUnitor.inv).IsMonoidal
  obtain ⟨e,⟨h, eq⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight J i
  let s : TensorIdentityAut C := ⟨Aut.of e,h⟩
  have spec (Z : C) : a.hom.app Z = J.map (s.app Z) ≫ b.hom.app Z := by
    have u : J.map (s.app Z) = 𝟙 _ ≫ a.hom.app Z ≫ b.inv.app Z ≫ 𝟙 _ :=
      NatTrans.congr_app eq Z
    rw [u, Category.id_comp, Category.comp_id, Category.assoc, b.inv_hom_id_app, Category.comp_id]
  refine ⟨s, spec, ?_⟩
  intro t ht
  exact TensorIdentityAut.ext fun Z =>
    J.map_injective ((cancel_mono (b.hom.app Z)).mp ((ht Z).symm.trans (spec Z)))

namespace FiniteSemisimpleBimoduleCategory.HasInverse
open CentralTranslationComparison
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (h : M.HasInverse)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] (a b : CentralTranslationComparison M.carrier F)

include h in
/-- The unique automorphism relating the two comparisons, evaluated at
every central object `Z` and every module object `m`. -/
theorem translation_difference :
    ∃! s : TensorIdentityAut (Center C), ∀ Z m,
      (a.iso Z m).hom = (s.app Z).f ⊵ₗ m ≫ (b.iso Z m).hom := by
  let (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1
  let := h.rightActionDual_isEquivalence
  let y := Classical.choice (h.moritaDual.nonempty_simples M.semisimple)
  let := DualModuleCategory.doubleDualIsEquivalence (C := C) k M.semisimple y.rep (Simple.not_isZero y.rep)
  let := DualModuleCategory.centerActionIsEquivalenceOfDoubleDual k C M.carrier
  obtain ⟨s, hs, un⟩ := TensorIdentityAut.existsUnique_of_fullyFaithful (toCenter M a) (toCenter M b)
  refine ⟨s, fun Z m => congrArg (evalCenter M m) (hs Z), ?_⟩
  intro t ht
  apply un
  intro Z
  apply Center.ext
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact ht Z m

end FiniteSemisimpleBimoduleCategory.HasInverse
end CatLib
