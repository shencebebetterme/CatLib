/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:27:12 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CenterMultiplication

/-!
# Isomorphisms between central transports

For an invertible bimodule, two central transports `F` and `G` carry a
monoidal isomorphism characterized by `χ_Z(m) ≫ m ◁ v_Z = ψ_Z(m)`.
For a relative product this computes the multiplication isomorphism
`G(F(Z)) ≅ H(Z)` on the generating balanced tensors `m ⊠ n`.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
    [M.rightActionDual.IsEquivalence] {F G : Center C ⥤ Center D} [F.Monoidal] [G.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison M.carrier (G ⋙ CenterOpposite.functor D))

open CentralTranslationComparison

/-- Recover a monoidal isomorphism on centers with a specified effect on
each module object. Both the opposite convention and the equivalence with
the dual category are removed by full faithfulness. -/
theorem CentralTranslationComparison.exists_iso :
    ∃ v : F ≅ G, v.hom.IsMonoidal ∧ ∀ Z m,
      (e.iso Z m).hom ≫ m ⊴ᵣ (v.hom.app Z).f = (d.iso Z m).hom := by
  let K := FusionCenter.mapEquivalence M.rightActionDual
  let i := (toCenter M e).symm ≪≫ toCenter M d
  let : i.hom.IsMonoidal := inferInstanceAs
    (NatTrans.IsMonoidal ((toCenter M e).inv ≫ (toCenter M d).hom))
  obtain ⟨j,⟨hj,hj'⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight K i
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight (CenterOpposite.functor D) j
  refine ⟨v,hv,fun Z m => ?_⟩
  have eq : (toCenter M e).hom ≫ Functor.whiskerRight
      (Functor.whiskerRight v.hom (CenterOpposite.functor D)) K = (toCenter M d).hom := by
    rw [hv', hj']
    exact Iso.hom_inv_id_assoc _ _
  exact congrArg (evalCenter M m) (NatTrans.congr_app eq Z)

end

universe u z
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C D E : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    (T : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier P.carrier)
    (p : P.HasInverse)
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))
    (f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E))

include p in
/-- The monoidal comparison `G(F(Z)) ≅ H(Z)` of the three transports
is obtained by sliding `Z` past `m` and `n` one at a time. -/
theorem BimoduleTensorProduct.exists_transport_iso :
    ∃ v : F ⋙ G ≅ H, v.hom.IsMonoidal ∧ ∀ Z m n,
      (T.outer.centralIso e d Z m n).hom ≫
        T.tensor.obj.toFunctor.obj (m,n) ⊴ᵣ (v.hom.app Z).f =
          (f.iso Z (T.tensor.obj.toFunctor.obj (m,n))).hom := by
  let := p.rightActionDual_isEquivalence
  obtain ⟨i,hi⟩ := T.exists_central_comparison_on_pure e d
  obtain ⟨v,hv,h⟩ := CentralTranslationComparison.exists_iso P i f
  refine ⟨v,hv,fun Z m n => ?_⟩
  rw [← hi]
  exact h Z _

end CatLib
