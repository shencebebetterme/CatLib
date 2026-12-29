/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:10:27 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Descent
public import CatLib.Classification.RankFour.RepA4.Marking
public import CatLib.TensorCategory.SimpleGroup.Properties
import CatLib.FusionCategory.Pointed.UnitCount

/-! # The three-cycle on the simple group of the central quotient

A transitive action on the nontrivial invertible objects of the category
of dimension four must be triality on the Klein four group.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
open CategoricalGroupAction TensorCategory LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Three D] [TensorGroupAction ℂ Three D]

private theorem mark_orbit {H : Type*} [Group H] [Finite H] {X : H → D}
    (hx : IsGroupOfSimples X) (card : Nat.card H = 4)
    (orbit : ∀ a b, a ≠ 1 → b ≠ 1 → ∃ g : Three, Nonempty (X b ≅ (act D g).obj (X a))) :
    ∃ Y : Klein → D, IsGroupOfSimples Y ∧
      ∀ g a, Nonempty ((act D g).obj (Y a) ≅ Y (rotate g a)) := by
  let := IsPGroup.commGroupOfCardEqPrimeSq (G := H) (p := 2) card
  choose f e using fun g : Three => (hx.map_of_isEquivalence (act D g)).exists_mulEquiv hx
  let ρ : Three →* MulAut H := MonoidHom.mk' f (by
    intro g h
    ext a
    exact hx.eq_of_iso ((e (g*h) a).some.symm ≪≫ (mulIso D g h).symm.app (X a) ≪≫
      (act D g).mapIso (e h a).some ≪≫ (e g (f h a)).some))
  have free (g : Three) (a : H) (ne : a ≠ 1) (fix : ρ g a = a) : g = 1 := by
    let := Fintype.ofFinite H
    let p : Three → {b : H // b ≠ 1} := fun h => ⟨ρ h a,mt ((ρ h).map_eq_one_iff.mp) ne⟩
    have bij : Function.Bijective p := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_,?_⟩
      · rintro ⟨b,nb⟩
        obtain ⟨h,⟨i⟩⟩ := orbit a b ne nb
        exact ⟨h,Subtype.ext (hx.eq_of_iso (i ≪≫ (e h a).some)).symm⟩
      · rw [Fintype.card_subtype_compl (· = (1 : H)), Fintype.card_subtype_eq,
          ← Nat.card_eq_fintype_card (α := H), card]
        exact card_three
    apply bij.injective
    exact Subtype.ext (show ρ g a = ρ 1 a by simp [fix])
  obtain ⟨u,hu⟩ := marked_plane ρ card free
  refine ⟨_,hx.comp_mulEquiv u,fun g a => ?_⟩
  rw [← hu]
  exact e g (u a)

theorem line_labels {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
    (E : C ≌ EquivariantObject Three D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]
    (kernel : ∀ i : SimpleClass C, IsTensorInvertible i.rep →
      IsSumOfTensorUnits (E.functor.obj i.rep).obj) :
    ∃ Y : Klein → D, IsGroupOfSimples Y ∧
      ∀ g a, Nonempty ((act D g).obj (Y a) ≅ Y (rotate g a)) := by
  let := SimpleClass.fintype ℂ D
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  have pt := orbit_pointed h E
  let X := fun a => ((simpleClassEquivTensorUnits pt).symm a).rep
  have hx : IsGroupOfSimples X := pt.isGroupOfSimples
  let := hx.finite
  apply mark_orbit hx
  · exact_mod_cast ((pointed_iff_card_units ℂ).mp pt).trans (orbit_dimension h E)
  intro a b na nb
  let := hx.simple a
  let := hx.simple b
  have ne (c) (nc : c ≠ 1) : ¬ Nonempty (X c ≅ 𝟙_ D) := fun ⟨i⟩ =>
    nc (hx.eq_of_iso (i ≪≫ (hx.unit_iso hx.simple_unit).some.symm))
  exact line_transitive h E kernel (X a) (X b) (ne a na) (ne b nb)

end CatLib.RankFour.RepA4
