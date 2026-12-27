/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:32:23 +08:00
-/
module

public import CatLib.TwoCategory.Gray.ActionBraiding

/-! # The loop braiding is inverse interchange on the swapped pair

The two unit functors of the cubical tensor are strictly the identity.
Their comparison isomorphisms just change the types of cells along
equalities. Removing the transports leaves a single Gray exchange.
-/

public section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory RelativeHalfBraiding
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : Type*} [Bicategory B] [Strict B] {I : B}

private theorem axes_hom (f g : I ⟶ I) :
    (axes (C := EndMonoidal I) (D := EndMonoidal I) f g).hom =
      eqToHom (show (𝟙 I ≫ g, f ≫ 𝟙 I) = (g ≫ 𝟙 I, 𝟙 I ≫ f) by simp) := by
  apply Prod.ext
  · rw [eqToHom_fst]
    change (λ_ g).hom ≫ (ρ_ g).inv = eqToHom _
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_trans]
  · rw [eqToHom_snd]
    change (ρ_ f).hom ≫ (λ_ f).inv = eqToHom _
    rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_trans]

omit [Strict B] in
private theorem changeBase_cross {X : B} (p : X = I)
    (T : EndMonoidal I × EndMonoidal I ⥤ EndMonoidal X) [T.Monoidal] (f g : I ⟶ I) :
    HEq (interchange (T ⋙ changeBase p) f g).hom (interchange T f g).hom := by
  subst X
  apply heq_of_eq
  change (interchange (T ⋙ 𝟭 _) f g).hom = _
  simp only [interchange,mapCrossing_hom,Functor.LaxMonoidal.comp_μ,
    Functor.OplaxMonoidal.comp_δ,Functor.id_map,Functor.LaxMonoidal.id_μ,
    Functor.OplaxMonoidal.id_δ,Functor.comp_map,Functor.id_obj,Category.comp_id]
  erw [Category.id_comp]

open scoped MonoidalCategory in
private theorem conjugate_heq {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y X' Y' : C} (a : X ⊗ Y ≅ Y ⊗ X) (i : X ≅ X') (j : Y ≅ Y')
    (hi : ∃ p : X = X', i.hom = eqToHom p) (hj : ∃ q : Y = Y', j.hom = eqToHom q) :
    HEq (conjugate a i j).hom a.hom := by
  obtain ⟨rfl,h⟩ := hi
  obtain ⟨rfl,k⟩ := hj
  have hi : i = Iso.refl X := Iso.ext h
  have hj : j = Iso.refl Y := Iso.ext k
  subst i
  subst j
  simp [conjugate]

omit [Strict B] in
private theorem endUnit_app {F : B ⥤ᵖ B} (e : F = Pseudofunctor.id B)
    (p : F.obj I = I) (f : I ⟶ I) :
    ∃ q, (endUnit e I p).hom.app f = eqToHom q := by
  subst F
  exact ⟨rfl,rfl⟩

namespace MonoidStructure
variable (G : MonoidStructure B)

theorem interchange_tensorEnd (f g : G.unit ⟶ G.unit) :
    (interchange (tensorEnd G.tensor G.unit) f g).hom = (G.interchanger g f).inv := by
  rw [interchange, mapCrossing_hom, axes_hom, eqToHom_map]
  simp only [interchanger, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
  rfl

/-- The type change is the equality `I ⊗ I = I` of the Gray monoid. -/
theorem braiding_heq (f g : G.unit ⟶ G.unit) :
    letI := G.braided
    HEq (BraidedCategory.braiding (C := EndMonoidal G.unit) f g).hom
      (G.interchanger g f).inv := by
  change HEq (G.unitTensor.unitors.crossing f g).hom _
  unfold Unital.crossing
  refine (conjugate_heq _ _ _ ?_ ?_).trans ((changeBase_cross (G.left_obj G.unit)
    (tensorEnd G.tensor G.unit) f g).trans (heq_of_eq (G.interchange_tensorEnd f g)))
  · obtain ⟨q,h⟩ := endUnit_app G.left (G.left_obj G.unit) f
    exact ⟨q,(Category.id_comp _).trans h⟩
  · obtain ⟨q,h⟩ := endUnit_app G.right (G.left_obj G.unit) g
    exact ⟨q,(Category.id_comp _).trans h⟩


/-- The braiding induced by the two partial tensor actions agrees with
the cubical Eckmann–Hilton braiding, without any linearity hypothesis. -/
theorem actions_braiding (f g : G.unit ⟶ G.unit) :
    (G.actions.endUnitBraiding g f).symm = G.braided.braiding f g := by
  apply Iso.ext
  exact eq_of_heq ((G.actions.endUnitBraiding_inv g f).trans (G.braiding_heq f g).symm)

theorem actions_braided :
    @reverseBraiding _ _ _ G.actions.endUnitInterchangeBraided = G.braided := by
  have ext (a b : BraidedCategory (EndMonoidal G.unit))
      (h : a.braiding = b.braiding) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact ext _ _ (funext fun f => funext fun g => G.actions_braiding f g)

end MonoidStructure
end CatLib.TwoCategory.Gray
