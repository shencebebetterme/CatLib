/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:49:15 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CentralAction
public import CatLib.TensorCategory.Module.RegularCentralComparison
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-!
# The translation characterization of the ENO center equivalence

For an invertible bimodule `M`, a tensor functor `F : Z(C) ⥤ Z(D)` represents
the canonical braided equivalence precisely when it identifies the two
translations `Z · m ≅ m · F(Z)` compatibly with both actions and tensor products.
In particular, the comparison can be computed on the original bimodule.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule

private theorem cancel_regular {A B C D E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalCategory E]
    (J : A ⥤ B) (K : B ⥤ C) (R : C ⥤ D) (U : E ≌ D) (I : E ⥤ C)
    [J.Monoidal] [K.Monoidal] [R.Monoidal] [R.IsEquivalence] [U.functor.Monoidal] [I.Monoidal]
    (h : MonoidallyIsomorphic U.functor (I ⋙ R)) :
    letI := U.inverseMonoidal
    MonoidallyIsomorphic (((J ⋙ K ⋙ R) ⋙ U.inverse) ⋙ I) (J ⋙ K) := by
  let := U.inverseMonoidal
  let F := J ⋙ K ⋙ R
  apply MonoidallyIsomorphic.cancel R
  exact (MonoidallyIsomorphic.assoc (F ⋙ U.inverse) I R).trans <|
    (h.symm.whiskerLeft _).trans <|
    (MonoidallyIsomorphic.assoc F U.inverse U.functor).trans <|
    ((MonoidallyIsomorphic.counit U).whiskerLeft F).trans <|
    (MonoidallyIsomorphic.rightUnitor F).trans (MonoidallyIsomorphic.assoc J K R).symm

namespace FiniteSemisimpleBimoduleCategory
section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] {M : FiniteSemisimpleBimoduleCategory k C D}
local instance (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1

/-- A monoidal change of the transported objects preserves the two action
comparisons. In the center of `C*_M` this is ordinary right whiskering. -/
def changeTransport [M.rightActionDual.IsEquivalence]
    {F G : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] [G.Monoidal]
    (e : CentralTranslationComparison M.carrier F) (i : F ≅ G) [i.hom.IsMonoidal] :
    CentralTranslationComparison M.carrier G := by
  let K := FusionCenter.mapEquivalence M.rightActionDual
  let j := CentralTranslationComparison.toCenter M e
  let : j.hom.IsMonoidal := inferInstanceAs (CentralTranslationComparison.toCenter M e).hom.IsMonoidal
  exact CentralTranslationComparison.ofCenter M (j ≪≫ Functor.isoWhiskerRight i K)
    (inferInstanceAs (NatTrans.IsMonoidal (j.hom ≫ Functor.whiskerRight i.hom K)))

end

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
local instance (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1

/-- Reversing the target half-braiding recovers the intermediate functor
`Z(C) ⥤ Z(Dᴹᵒᵖ)` defined by the right translation equivalence. -/
theorem HasInverse.centerEquivalence_transport (h : M.HasInverse) :
    letI := h.rightActionDual_isEquivalence
    MonoidallyIsomorphic (h.centerEquivalence.equiv.functor ⋙ CenterOpposite.functor D)
      M.centralTransport := by
  let := h.rightActionDual_isEquivalence
  let (X : D) : (actionLeft D X).Additive := inferInstanceAs (tensorLeft X).Additive
  let (X : D) : (actionLeft D X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  let (X : D) : (actionRight D X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : D) : (actionRight D X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let := DualModuleCategory.regularDoubleDualIsEquivalence k D
  let E := FusionCenter.linearMapEquivalence (k := k) M.rightActionDual
  let := E.equiv.inverseMonoidal
  let R := FusionCenter.mapEquivalence (regularMoritaDualEquivalence k D).equiv.functor
  let B := DualModuleCategory.centerEquivalence k D D
  let L := regular k D
  let : L.rightActionDual.IsEquivalence := regular_hasInverse.rightActionDual_isEquivalence
  let a : CentralTranslationComparison L.carrier (CenterOpposite.functor D) :=
    CentralTranslationComparison.regular D
  let := reverseBraiding (Center (DualModuleCategory D D k))
  exact cancel_regular (DualModuleCategory.centerAction C M.carrier k) E.equiv.inverse R B.equiv
    (CenterOpposite.functor D) ⟨CentralTranslationComparison.toCenter L a,
      inferInstanceAs (CentralTranslationComparison.toCenter L a).hom.IsMonoidal⟩

/-- The center equivalence is determined by its action on the bimodule.
This criterion works for any tensor functor `F`, without assuming that `F`
is braided or an equivalence. -/
theorem HasInverse.isomorphic_iff_translation (h : M.HasInverse) (F : Center C ⥤ Center D)
    [F.Monoidal] :
    MonoidallyIsomorphic h.centerEquivalence.equiv.functor F ↔
      Nonempty (CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)) := by
  let := h.rightActionDual_isEquivalence
  constructor
  · intro t
    obtain ⟨i, hi⟩ := h.centerEquivalence_transport.symm.trans
      (t.whiskerRight (CenterOpposite.functor D))
    exact ⟨changeTransport M.centralComparison i⟩
  · rintro ⟨a⟩
    exact MonoidallyIsomorphic.cancel (CenterOpposite.functor D)
      (h.centerEquivalence_transport.trans
        (CentralTranslationComparison.unique M M.centralComparison a))

/-- The coherent identification `Z · m ≅ m · F_M(Z)` for the genuine
braided equivalence `F_M : Z(C) ≃ Z(D)`. -/
def HasInverse.translation (h : M.HasInverse) : CentralTranslationComparison M.carrier
    (h.centerEquivalence.equiv.functor ⋙ CenterOpposite.functor D) :=
  Classical.choice ((h.isomorphic_iff_translation _).mp (MonoidallyIsomorphic.refl _))

/-- Move `Z` from the left of `m` to the right using the original actions. -/
def HasInverse.translationIso (h : M.HasInverse) (Z : Center C) (m : M.carrier) :
    Z.1 ⊙ₗ m ≅ m ⊙ᵣ (h.centerEquivalence.equiv.functor.obj Z).1 :=
  h.translation.iso Z m

end FiniteSemisimpleBimoduleCategory
end CatLib
