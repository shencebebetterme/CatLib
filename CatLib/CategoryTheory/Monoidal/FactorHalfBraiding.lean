/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:41:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorBraiding
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Assembling a braiding from half-braidings on two families of factors -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFactors
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C A B : Type*} [Category* C] [MonoidalCategory C] (P : TensorFactors C A B)
variable (a : ∀ i, HalfBraiding (P.first i)) (b : ∀ g, HalfBraiding (P.second g))

def assemble (X : C) : HalfBraiding X :=
  TensorIdentityAut.transportHalfBraiding
    (Center.tensorObj ⟨_,a (P.left X)⟩ ⟨_,b (P.right X)⟩).2 (P.decompose X).symm

omit [MonoidalCategory C] in
private theorem twice {X Y : C} (e : X ≅ Y) : e.symm.symm = e := rfl

theorem dual_cross {X Y Z : C} (f : Y ⊗ X ≅ X ⊗ Y) (g : Z ⊗ X ≅ X ⊗ Z) :
    crossLeft f g = (crossRight f.symm g.symm).symm := by
  apply Iso.ext
  simp only [crossLeft,crossRight,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,Iso.trans_inv,
    whiskerLeftIso_hom,whiskerRightIso_hom,whiskerLeftIso_inv,whiskerRightIso_inv,Category.assoc]

theorem reciprocal {Y : C} (d : HalfBraiding Y)
    (ha : ∀ i, (a i).β Y = (d.β (P.first i)).symm)
    (hb : ∀ g, (b g).β Y = (d.β (P.second g)).symm) (X : C) :
    (P.assemble a b X).β Y = (d.β X).symm := by
  change whiskerRightIso (P.decompose X) Y ≪≫
    crossLeft ((a (P.left X)).β Y) ((b (P.right X)).β Y) ≪≫
    whiskerLeftIso Y (P.decompose X).symm = _
  rw [ha,hb,dual_cross,twice,twice,
    ← show d.β (P.first (P.left X) ⊗ P.second (P.right X)) =
      crossRight (d.β _) (d.β _) from Iso.ext (d.monoidal ..)]
  apply Iso.ext
  simp only [Iso.trans_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Iso.symm_hom]
  apply (cancel_epi (d.β X).hom).mp
  rw [← Category.assoc,← d.naturality,Category.assoc,Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Iso.hom_inv_id]

variable (u : ∀ i, HalfBraiding (P.first i)) (v : ∀ g, HalfBraiding (P.second g))

theorem compatible
    (aa : ∀ i j, (a i).β (P.first j) = ((u j).β (P.first i)).symm)
    (ab : ∀ i g, (a i).β (P.second g) = ((v g).β (P.first i)).symm)
    (ba : ∀ g i, (b g).β (P.first i) = ((u i).β (P.second g)).symm)
    (bb : ∀ g h, (b g).β (P.second h) = ((v h).β (P.second g)).symm)
    (X Y : C) : (P.assemble a b X).β Y = ((P.assemble u v Y).β X).symm := by
  suffices h : (P.assemble u v Y).β X = ((P.assemble a b X).β Y).symm by rw [h,twice]
  apply P.reciprocal
  · intro j
    rw [P.reciprocal a b (u j) (fun i => aa i j) (fun g => ba g j),twice]
  · intro h
    rw [P.reciprocal a b (v h) (fun i => ab i h) (fun g => bb g h),twice]


@[instance_reducible] def ofReciprocal (l r : ∀ X : C, HalfBraiding X)
    (eq : ∀ X Y, (l X).β Y = ((r Y).β X).symm) : BraidedCategory C where
  braiding X := (l X).β
  braiding_naturality_right X _ _ f := (l X).naturality f
  braiding_naturality_left {X Y} f Z := by
    rw [eq,eq,Iso.symm_hom,Iso.symm_hom]
    apply (cancel_epi ((r Z).β X).hom).mp
    rw [← Category.assoc,← (r Z).naturality,Category.assoc,Iso.hom_inv_id,
      Category.comp_id,Iso.hom_inv_id_assoc]
  hexagon_forward X Y Z := by simp
  hexagon_reverse X Y Z := by
    have h : (l (X ⊗ Y)).β Z = crossLeft ((l X).β Z) ((l Y).β Z) := by
      rw [eq,eq,eq,dual_cross,twice,twice]
      exact congrArg Iso.symm (Iso.ext ((r Z).monoidal X Y))
    rw [h]
    simp [crossLeft]

/-- It suffices to extend the rows and inverse columns on each generating family.
Agreement is only required on the four kinds of pairs of generators. -/
theorem valid_of_halfBraidings
    (c : ∀ i j, P.first i ⊗ P.first j ≅ P.first j ⊗ P.first i) (t : P.Triple)
    (aa : ∀ i j, (a i).β (P.first j) = c i j)
    (ab : ∀ i g, (a i).β (P.second g) = t.lower i g)
    (ba : ∀ g i, (b g).β (P.first i) = t.upper g i)
    (bb : ∀ g h, (b g).β (P.second h) = t.exchange g h)
    (uu : ∀ j i, (u j).β (P.first i) = (c i j).symm)
    (uv : ∀ j g, (u j).β (P.second g) = (t.upper g j).symm)
    (vu : ∀ g i, (v g).β (P.first i) = (t.lower i g).symm)
    (vv : ∀ h g, (v h).β (P.second g) = (t.exchange g h).symm) : t.Valid c := by
  have h₁ (i j) := (aa i j).trans (congrArg Iso.symm (uu j i)).symm
  have h₂ (i g) := (ab i g).trans (congrArg Iso.symm (vu g i)).symm
  have h₃ (g i) := (ba g i).trans (congrArg Iso.symm (uv i g)).symm
  have h₄ (g h) := (bb g h).trans (congrArg Iso.symm (vv h g)).symm
  let m := ofReciprocal (P.assemble a b) (P.assemble u v) (P.compatible a b u v h₁ h₂ h₃ h₄)
  have fst (X : C) (i : A) : (P.assemble a b X).β (P.first i) = ((u i).β X).symm :=
    P.reciprocal a b (u i) (fun j => h₁ j i) (fun g => h₃ g i) X
  have snd (X : C) (g : B) : (P.assemble a b X).β (P.second g) = ((v g).β X).symm :=
    P.reciprocal a b (v g) (fun j => h₂ j g) (fun h => h₄ h g) X
  have over : Over (P := P) c m := fun i j =>
    (fst (P.first i) j).trans (congrArg Iso.symm (uu j i))
  have e : P.extract m = t := by
    apply Triple.ext
    · exact funext fun i => funext fun g => (snd (P.first i) g).trans (congrArg Iso.symm (vu g i))
    · exact funext fun g => funext fun i => (fst (P.second g) i).trans (congrArg Iso.symm (uv i g))
    · exact funext fun g => funext fun h => (snd (P.second g) h).trans (congrArg Iso.symm (vv h g))
  exact e ▸ valid c m over

end CatLib.TensorFactors
