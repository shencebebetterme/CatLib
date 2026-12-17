/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:31:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnframedSplitting

/-! # A one-strand layout at every position -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

open BraidPadding (powerMap move_powerMap powerMap_comp powerMap_id full_balance)
variable (X : C)
local notation "D₀" => fun _ : J => X
local notation "F₀" => fun _ : Unit => X
def uniform (_ : J) : Layout (fun _ : Unit => X) X :=
  ⟨1,fun _ => (),(λ_ X).inv⟩

local notation "M" => assemble (fun _ : J => X) (uniform X)

omit [BraidedCategory C] in
theorem uniform_size (l : List J) : (M l).size = l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg Nat.succ ih

omit [BraidedCategory C] in
instance uniform_iso (l : List J) : IsIso (M l).map :=
  assemble_iso _ _ (fun _ => inferInstanceAs (IsIso (λ_ X).inv)) l

omit [BraidedCategory C] in
theorem uniform_cons (j : J) (l : List J) : (M (j::l)).map = (M l).map ▷ X := by
  change ((M l).map ⊗ₘ (λ_ X).inv) ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ X = _
  rw [triangle_assoc_comp_right,tensorHom_comp_whiskerLeft,Iso.inv_hom_id,tensorHom_id]

def toPower : (l : List J) → obj (fun _ : J => X) l ≅ BraidPadding.word X (M l).size
  | [] => Iso.refl _
  | _::l => whiskerRightIso (toPower l) X

omit [BraidedCategory C] in
theorem flat_incl (l : List J) :
    (M l).map ≫ incl (F₀) (M l).colors =
      (toPower X l).hom ≫ powerMap (biproduct.ι (F₀) ()) (M l).size := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [uniform_cons]
    change (M l).map ▷ X ≫ (incl (F₀) (M l).colors ⊗ₘ biproduct.ι (F₀) ()) =
      (toPower X l).hom ▷ X ≫
        (powerMap (biproduct.ι (F₀) ()) (M l).size ⊗ₘ biproduct.ι (F₀) ())
    rw [whiskerRight_comp_tensorHom,whiskerRight_comp_tensorHom,ih]

theorem flat_action (l : List J) (a : GroupOn (M l).size) :
    (M l).map ≫ block (F₀) (M l).colors (M l).colors a =
      (toPower X l).hom ≫ BraidPadding.move X a ≫ (toPower X l).inv ≫ (M l).map := by
  change (M l).map ≫ incl (F₀) (M l).colors ≫ BraidPadding.move (⨁ (F₀)) a ≫
    proj (F₀) (M l).colors = _
  rw [← Category.assoc,flat_incl,Category.assoc,← Category.assoc (powerMap _ _),
    ← move_powerMap,Category.assoc]
  have h := flat_incl X l
  rw [← Iso.inv_comp_eq] at h
  rw [← h,Category.assoc,Category.assoc,incl_proj,Category.comp_id]

theorem flat_correction (l : List J) :
    correction t (D₀) l ≫ (toPower X l).hom =
      (toPower X l).hom ≫ powerMap (t.θ.inv.app X) (M l).size := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change (correction t (D₀) l ⊗ₘ t.θ.inv.app X) ≫ (toPower X l).hom ▷ X =
      (toPower X l).hom ▷ X ≫ (powerMap (t.θ.inv.app X) (M l).size ⊗ₘ t.θ.inv.app X)
    erw [tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,ih]

theorem move_full (n : ℕ) :
    BraidPadding.move X (fullTwist n) =
      t.θ.hom.app (BraidPadding.word X n) ≫ powerMap (t.θ.inv.app X) n := by
  have u : t.θ.hom.app X ≫ t.θ.inv.app X = 𝟙 X := t.θ.hom_inv_id_app X
  erw [← full_balance,Category.assoc,← powerMap_comp,u,powerMap_id,Category.comp_id]

theorem uniform_full (l : List J) : (M l).Acts 0 (M l).size
    (t.θ.hom.app (obj (D₀) l) ≫ correction t (D₀) l) := by
  refine ⟨by simp,?_⟩
  have nat : (toPower X l).hom ≫ t.θ.hom.app (BraidPadding.word X (M l).size) =
    t.θ.hom.app (obj (D₀) l) ≫ (toPower X l).hom := t.θ.hom.naturality _
  rw [full_interval,flat_action,move_full t X,Category.assoc,← Category.assoc,nat,
    Category.assoc,← Category.assoc (toPower X l).hom,← flat_correction,Category.assoc,
    Iso.hom_inv_id_assoc,Category.assoc]

theorem uniform_suffix (z v : List J) :
    ((M z).join (M v)).Acts 0 (M v).size (obj (D₀) z ◁
      (t.θ.hom.app (obj (D₀) v) ≫ correction t (D₀) v)) := by
  have stable : (M v).colors ∘ endpointPerm _ (fullTwist (M v).size) = (M v).colors := by
    rw [full_pure]; rfl
  have h := (uniform_full t X v).2
  rw [full_interval] at h
  refine ⟨show 0+(M v).size ≤ (M z).size+(M v).size from by omega,?_⟩
  simp only [Layout.join]
  rw [← back_full,Category.assoc,back_action (F₀) _ _ stable,← Category.assoc,
    tensorHom_comp_whiskerLeft,h,whiskerLeft_comp_tensorHom_assoc]

theorem plain_acts (u v z : List J) :
    (M (u ++ (v ++ z))).Acts (M u).size (M v).size (unframed t (D₀) u v z) := by
  unfold unframed inside
  rw [cut_assemble,cut_assemble]
  have h := (uniform_suffix t X z v).pre (cut (D₀) v z)
  simpa only [Nat.add_zero] using (h.front (M u)).pre (cut (D₀) u (v ++ z))

end Slots
end CatLib.Frobenius.Disk
