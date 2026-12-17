/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:39:43 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CentralComparison

/-!
# Transport on centers depends only on the bimodule class

An invertible `(C,D)`-bimodule `M` determines a linear braided equivalence
`Z(C) ≃ Z(D)`. The intermediate functor to `Z(Dᴹᵒᵖ)` identifies the two
central translations on `M`. Pulling back this identification along a
bimodule equivalence proves independence of the representative.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule

namespace FiniteSemisimpleBimoduleCategory
section Comparison
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
    [M.rightActionDual.IsEquivalence]
local instance (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1
local notation "J" => DualModuleCategory.centerAction C M.carrier k
local notation "K" => Functor.asEquivalence (FusionCenter.mapEquivalence M.rightActionDual)

/-- The unique transport `F` with `Z · m ≅ m · F(Z)` in the right action
convention. Its target is the center of the reversed tensor product on `D`. -/
def centralTransport : Center C ⥤ Center Dᴹᵒᵖ :=
  J ⋙ (K).inverse

instance : M.centralTransport.Monoidal := by
  let : (K).functor.Monoidal := inferInstanceAs (FusionCenter.mapEquivalence M.rightActionDual).Monoidal
  let := (K).inverseMonoidal
  exact inferInstanceAs ((J ⋙ (K).inverse).Monoidal)

/-- Evaluating the counit of the center equivalence on the left central action
compares the translations by `Z` and `F(Z)`. -/
def centralComparison : CentralTranslationComparison M.carrier M.centralTransport := by
  let : (K).functor.Monoidal := inferInstanceAs (FusionCenter.mapEquivalence M.rightActionDual).Monoidal
  let := (K).inverseMonoidal
  let : (K).counitIso.hom.IsMonoidal := inferInstanceAs (K).counit.IsMonoidal
  let i := (Functor.rightUnitor J).symm ≪≫
    Functor.isoWhiskerLeft J (K).counitIso.symm ≪≫
    (Functor.associator J (K).inverse (K).functor).symm
  let hi : i.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.rightUnitor J).inv ≫ Functor.whiskerLeft J (K).counitIso.inv ≫
      (Functor.associator J (K).inverse (K).functor).inv))
  exact CentralTranslationComparison.ofCenter M i hi

/-- A fully faithful bimodule functor identifies the two center transports
when both right actions are equivalences onto their module duals. -/
theorem centralTransport_iso (N : FiniteSemisimpleBimoduleCategory k C D)
    [N.rightActionDual.IsEquivalence] (T : BimoduleFunctor C D M.carrier N.carrier)
    (ff : T.toFunctor.FullyFaithful) :
    ∃ i : M.centralTransport ≅ N.centralTransport, i.hom.IsMonoidal :=
  CentralTranslationComparison.unique M M.centralComparison (N.centralComparison.pull T ff)

end Comparison

section ComparisonAlongEquivalence

private theorem reassociate_iso {A B B' E P Q : Type*}
    [Category* A] [Category* B] [Category* B'] [Category* E] [Category* P] [Category* Q]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory B'] [MonoidalCategory E]
    [MonoidalCategory P] [MonoidalCategory Q]
    (J : A ⥤ B) (K : B ⥤ E) (J' : A ⥤ B') (K' : B' ⥤ E) (L : E ⥤ P) (U : P ⥤ Q)
    [J.Monoidal] [K.Monoidal] [J'.Monoidal] [K'.Monoidal] [L.Monoidal] [U.Monoidal]
    (v : J ⋙ K ≅ J' ⋙ K') [v.hom.IsMonoidal] :
    ∃ i : (J ⋙ K ⋙ L) ⋙ U ≅ (J' ⋙ K' ⋙ L) ⋙ U, i.hom.IsMonoidal := by
  let w := (Functor.associator J K L).symm ≪≫
    Functor.isoWhiskerRight v L ≪≫ Functor.associator J' K' L
  let : w.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator J K L).inv ≫ Functor.whiskerRight v.hom L ≫
      (Functor.associator J' K' L).hom))
  exact ⟨Functor.isoWhiskerRight w U,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight w.hom U))⟩

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}

/-- A bimodule equivalence `M ≃ N` induces a monoidal isomorphism between
the corresponding linear braided equivalences `Z(C) ≃ Z(D)`. -/
theorem HasInverse.centerEquivalence_isomorphic (h : M.HasInverse) (j : N.HasInverse)
    (T : BimoduleCategoryEquivalence C D M.carrier N.carrier) :
    h.centerEquivalence.Isomorphic j.centerEquivalence := by
  let := h.rightActionDual_isEquivalence
  let := j.rightActionDual_isEquivalence
  obtain ⟨v, hv⟩ := M.centralTransport_iso N T.functor T.toEquivalence.fullyFaithfulFunctor
  let (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1
  let (X : C) : PreservesFiniteColimits (actionLeft N.carrier X) := (N.leftBy X).1
  let (X : D) : (actionLeft D X).Additive := inferInstanceAs (tensorLeft X).Additive
  let (X : D) : (actionLeft D X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  let (X : D) : (actionRight D X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : D) : (actionRight D X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let := DualModuleCategory.regularDoubleDualIsEquivalence k D
  let E := FusionCenter.linearMapEquivalence (k := k) M.rightActionDual
  let E' := FusionCenter.linearMapEquivalence (k := k) N.rightActionDual
  let R := FusionCenter.mapEquivalence (regularMoritaDualEquivalence k D).equiv.functor
  let B := DualModuleCategory.centerEquivalence k D D
  let := E.equiv.inverseMonoidal
  let := E'.equiv.inverseMonoidal
  let := reverseBraiding (Center (DualModuleCategory D D k))
  let := B.equiv.inverseMonoidal
  exact reassociate_iso (DualModuleCategory.centerAction C M.carrier k) E.equiv.inverse
    (DualModuleCategory.centerAction C N.carrier k) E'.equiv.inverse R B.equiv.inverse v

end ComparisonAlongEquivalence
end FiniteSemisimpleBimoduleCategory

namespace InvertibleBimoduleClass
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]

/-- An invertible interface class determines a class of linear braided
equivalences from `Z(C)` to `Z(D)`. -/
def centerTransport : InvertibleBimoduleClass.{u+1,u} k C D →
    Quotient (LinearBraidedEquivalence.setoid (k := k) (C := Center C) (D := Center D)) :=
  Quotient.map (fun M => M.property.centerEquivalence) fun M N h =>
    Nonempty.elim h fun T => M.property.centerEquivalence_isomorphic N.property T

/-- On a representative, `centerTransport` is the comparison of the two
central translation functors. -/
theorem centerTransport_of (M : InvertibleBimoduleRepresentative.{u+1,u} k C D) :
    centerTransport (of M) = Quotient.mk _ M.property.centerEquivalence := rfl

/-- The center autoequivalence of an invertible bimodule class. We use
the inverse to transport from right to left, as in ENO §5. -/
def centerAction (x : InvertibleBimoduleClass.{u+1,u} k C C) :
    BraidedAutEquivClass k (Center C) :=
  (show BraidedAutEquivClass k (Center C) from x.centerTransport)⁻¹

/-- The class associated to `M` is represented by the inverse of the
left-to-right center equivalence `F_M`. -/
theorem centerAction_of (M : InvertibleBimoduleRepresentative.{u+1,u} k C C) :
    centerAction (of M) = BraidedAutEquivClass.of M.property.centerEquivalence.symm :=
  (BraidedAutEquivClass.of_symm _).symm


/-- Inserting the counit gives a natural monoidal cancellation
`(A ⋙ (F⁻¹ ⋙ F)) ⋙ A⁻¹ ≅ 𝟭`. -/
private theorem cancel_comparison {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory Z]
    (A : X ≌ Y) (F : Z ≌ Y) [A.functor.Monoidal] [F.functor.Monoidal] :
    letI := A.inverseMonoidal
    letI := F.inverseMonoidal
    ∃ i : (A.functor ⋙ F.inverse ⋙ F.functor) ⋙ A.inverse ≅ 𝟭 X, i.hom.IsMonoidal := by
  let := A.inverseMonoidal
  let := F.inverseMonoidal
  let : A.unitIso.hom.IsMonoidal := inferInstanceAs A.unit.IsMonoidal
  let : F.counitIso.hom.IsMonoidal := inferInstanceAs F.counit.IsMonoidal
  let v := Functor.isoWhiskerLeft A.functor F.counitIso ≪≫ Functor.rightUnitor A.functor
  let : v.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft A.functor F.counitIso.hom ≫ (Functor.rightUnitor A.functor).hom))
  exact ⟨Functor.isoWhiskerRight v A.inverse ≪≫ A.unitIso.symm, inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight v.hom A.inverse ≫ A.unitIso.inv))⟩

/-- The regular bimodule has trivial center action. -/
@[simp] theorem centerAction_regular : centerAction (regular k C) = 1 := by
  change (BraidedAutEquivClass.of
    (FiniteSemisimpleBimoduleCategory.regular_hasInverse (k := k) (C := C)).centerEquivalence)⁻¹ = 1
  rw [inv_eq_one]
  apply BraidedAutEquivClass.of_eq_iff.mpr
  let (X : C) : (actionLeft C X).Additive := inferInstanceAs (tensorLeft X).Additive
  let (X : C) : (actionLeft C X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  let (X : C) : (actionRight C X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : C) : (actionRight C X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let := DualModuleCategory.regularDoubleDualIsEquivalence k C
  let E := FusionCenter.linearMapEquivalence (k := k) (regularMoritaDualEquivalence k C).equiv.functor
  let F := E.equiv
  let : F.functor.Monoidal := inferInstanceAs E.equiv.functor.Monoidal
  let B := DualModuleCategory.centerEquivalence k C C
  let := reverseBraiding (Center (DualModuleCategory C C k))
  exact cancel_comparison B.equiv F

end InvertibleBimoduleClass
end CatLib
