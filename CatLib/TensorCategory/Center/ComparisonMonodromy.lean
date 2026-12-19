/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:26:04 +08:00
-/
module

public import CatLib.TensorCategory.Center.SectionComparison
public import CatLib.FusionCategory.Center.IdentityAutTransport

/-! # Monodromy compatibility from agreement on the positive section -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {M : Type*} [Category* M] [MonoidalLeftAction C M]
    {Z W Y T : Center C} {m n : M}
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C

omit [BraidedCategory C] in
theorem combine_map (r : Z ⟶ Y) (g : W.1 ⊙ₗ m ⟶ T.1 ⊙ₗ m) :
    combine Z W Y T (r.f ⊵ₗ m) g =
      leftActionMap Z.1 W T g ≫ (r.f ▷ T.1) ⊵ₗ m := by
  have u : leftActionMap T.1 Z Y (r.f ⊵ₗ m) = (T.1 ◁ r.f) ⊵ₗ m :=
    (whiskerLeft_actionHomLeft _ _ _).symm
  have q : (β_ Z T).hom ≫ T ◁ r ≫ (β_ Y T).inv = r ▷ T := by
    rw [← Category.assoc,← BraidedCategory.braiding_naturality_left,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  have w := congrArg Center.Hom.f q
  simp only [Center.comp_f,Center.whiskerLeft_f,Center.whiskerRight_f] at w
  rw [combine,u,← comp_actionHomLeft (T.1 ◁ r.f),← comp_actionHomLeft,w]

variable {G : Center C ⥤ Center C} [G.Braided]

def patch (X : C) (Z : Center C) (r : (P).obj X ≅ G.obj ((P).obj X)) :
    (P).obj X ⊗ G.obj Z ≅ G.obj ((P).obj X ⊗ Z) :=
  (r ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso G _ _

theorem patch_turn (X : C) (Z : Center C) (r : (P).obj X ≅ G.obj ((P).obj X)) :
    (patch X Z r).hom.f ≫ (G.map (doubleBraiding ((P).obj X) Z).hom).f =
      turn X (G.obj Z) ≫ (patch X Z r).hom.f := by
  unfold turn
  rw [← Center.comp_f,← Center.comp_f]
  apply congrArg Center.Hom.f
  simp only [patch,Iso.trans_hom,Functor.Monoidal.μIso_hom,tensorIso_hom,Iso.refl_hom,
    tensorHom_id,Category.assoc,μ_map_doubleBraiding]
  simp [doubleBraiding]

theorem Comparison.compatible (a : Comparison M (𝟭 (Center C)) G)
    (t : ∀ X : C, ∃ r : (P).obj X ≅ G.obj ((P).obj X), ∀ m : M,
      (a.iso ((P).obj X) m).hom = r.hom.f ⊵ₗ m)
    (Z : Center C) (m : M) : Compatible Z (G.obj Z) (a.iso Z m).hom := by
  intro X
  obtain ⟨r,w⟩ := t X
  let s := patch X Z r
  let d := leftActionMap X Z (G.obj Z) (a.iso Z m).hom
  have u : (a.iso ((P).obj X ⊗ Z) m).hom = d ≫ s.hom.f ⊵ₗ m := by
    have q := a.tensor ((P).obj X) Z m
    rw [w] at q
    change (𝟙 (X ⊗ Z.1)) ⊵ₗ m ≫ _ =
      combine ((P).obj X) Z (G.obj ((P).obj X)) (G.obj Z) (r.hom.f ⊵ₗ m)
        (a.iso Z m).hom ≫ (μ G _ _).f ⊵ₗ m at q
    rw [id_actionHomLeft,Category.id_comp,combine_map,Category.assoc,
      ← comp_actionHomLeft] at q
    simp only [s,patch,Iso.trans_hom,Functor.Monoidal.μIso_hom,tensorIso_hom,Iso.refl_hom,
      tensorHom_id,Center.comp_f,Center.whiskerRight_f]
    exact q
  have c := a.central (doubleBraiding ((P).obj X) Z).hom m
  unfold s at u
  rw [u,Category.assoc d,← comp_actionHomLeft,patch_turn,comp_actionHomLeft,← Category.assoc d] at c
  let : IsIso s.hom.f := (Center.forget C).map_isIso s.hom
  apply (cancel_mono (s.hom.f ⊵ₗ m)).mp
  rw [Category.assoc]
  exact c
end CatLib.SectionTransport
