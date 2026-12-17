/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:22:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionImage

/-! # Induction on tensor autoequivalences up to monoidal isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
attribute [local instance] centerRigid FusionCategory.center
local notation "U" => Center.forget C

open BraidedAutEquivClass
variable (k) (P Q : C ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
    [Q.Monoidal] [Q.IsEquivalence] [Q.Additive] [Q.Linear k]

def induce : BraidedAutEquivClass k (Center C) := of (linearMapEquivalence (k := k) P)

theorem induce_eq_iff : induce k P = induce k Q ↔
    MonoidallyIsomorphic ((U) ⋙ P) ((U) ⋙ Q) := by
  rw [induce,induce,of_eq_iff,isInduced_iff]
  exact ⟨(mapEquivalence_forget P).symm.trans, (mapEquivalence_forget P).trans⟩

theorem induce_comp : induce k (P ⋙ Q) = induce k Q * induce k P := by
  symm
  rw [induce,induce,induce,of_mul,of_eq_iff,isInduced_iff]
  exact (MonoidallyIsomorphic.assoc (mapEquivalence P) (mapEquivalence Q) (U)).trans
    (((mapEquivalence_forget Q).whiskerLeft _).trans
    ((MonoidallyIsomorphic.assoc _ _ _).symm.trans
    (((mapEquivalence_forget P).whiskerRight _).trans (MonoidallyIsomorphic.assoc _ _ _))))

theorem induce_eq_one_iff : induce k P = 1 ↔ MonoidallyIsomorphic (U) ((U) ⋙ P) := by
  rw [eq_comm]
  have h : MonoidallyIsomorphic (𝟭 (Center C) ⋙ (U)) (U) :=
    ⟨(U).leftUnitor, inferInstanceAs (NatTrans.IsMonoidal (U).leftUnitor.hom)⟩
  change of (LinearBraidedEquivalence.refl (k := k) (C := Center C)) =
    of (linearMapEquivalence P) ↔ _
  rw [of_eq_iff,isInduced_iff]
  exact ⟨h.symm.trans,h.trans⟩

theorem induce_id : induce k (𝟭 C) = 1 :=
  (induce_eq_one_iff k _).mpr (MonoidallyIsomorphic.rightUnitor _).symm

/-- Nikshych–Riepel, Remark 6.6. The tensor section of the forgetful
functor for a braided category makes induction injective. -/
theorem induce_injective [BraidedCategory C] :
    induce k P = induce k Q ↔ MonoidallyIsomorphic P Q := by
  rw [induce_eq_iff]
  refine ⟨fun h => ?_,fun h => h.whiskerLeft _⟩
  let J := Center.ofBraided C
  have t := h.whiskerLeft J
  let i (R : C ⥤ C) [R.Monoidal] : J ⋙ (U) ⋙ R ≅ R :=
    NatIso.ofComponents (fun X => Iso.refl (R.obj X)) (fun f =>
      (Category.comp_id (R.map f)).trans (Category.id_comp _).symm)
  have c (R : C ⥤ C) [R.Monoidal] : MonoidallyIsomorphic (J ⋙ (U) ⋙ R) R := by
    refine ⟨i R,⟨?_,fun X Y => ?_⟩⟩
    · change ((Functor.LaxMonoidal.ε R ≫ R.map (𝟙 _)) ≫ R.map (𝟙 _)) ≫ 𝟙 _ = _
      simp
    · change ((Functor.LaxMonoidal.μ R X Y ≫ R.map (𝟙 _)) ≫ R.map (𝟙 _)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ R X Y
      simp
  exact (c P).symm.trans (t.trans (c Q))

end CatLib.FusionCenter
