/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:09:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ListLayout
public import CatLib.FusionCategory.Frobenius.IntervalInfinity

/-! # The action of a twist with arbitrary strands on either side -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}


theorem back_full (n m : ℕ) : back n m (fullTwist m) = twist (strand (n+m)) 0 m := by
  suffices Places (strand (n+m)) 0 (back n m) from this.twist_map
  intro k
  rw [back_generator,Nat.zero_add,strand,dite_eq_left (by omega)]
  rfl

theorem front_interval (m : ℕ) (h : i+d ≤ n) :
    front n m (twist (strand n) i d) = twist (strand (n+m)) (m+i) d := by
  let H := strand_artin n
  rw [← (placed H i d h).twist_map]
  suffices Places (strand (n+m)) (m+i) ((front n m).comp (place H i d h)) from this.twist_map
  intro k
  rw [MonoidHom.comp_apply,placed H i d h,strand,dite_eq_left (by omega),front_generator,
    strand,dite_eq_left (by omega)]
  congr 1
  ext
  dsimp
  omega

namespace Layout

def Acts (L : Layout F X) (i d : ℕ) (f : X ⟶ X) : Prop :=
  i+d ≤ L.size ∧
  L.map ≫ block F L.colors L.colors (twist (strand L.size) i d) = f ≫ L.map

variable (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
local notation "θ" => t.θ.hom.app

include ht in
theorem full (L : Layout F X) : L.Acts 0 L.size (θ X) := by
  refine ⟨by simp,?_⟩
  rw [full_interval]
  change L.map ≫ incl F L.colors ≫ BraidPadding.move (⨁ F) (fullTwist _) ≫ proj F L.colors = _
  have nat {U V : C} (f : U ⟶ V) : f ≫ θ V = θ U ≫ f := t.θ.hom.naturality f
  rw [BraidPadding.twist_free_full t _ ht,← nat,← Category.assoc (incl F _),incl_proj,
    Category.id_comp,nat]

theorem Acts.pre {L : Layout F X} {f : X ⟶ X} (h : L.Acts i d f)
    (e : Y ≅ X) : (L.pre F e.hom).Acts i d (e.hom ≫ f ≫ e.inv) := by
  refine ⟨h.1,?_⟩
  simp only [Layout.pre]
  rw [Category.assoc,h.2,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]

theorem Acts.front {L : Layout F X} {f : X ⟶ X} (h : L.Acts i d f) (R : Layout F Y) :
    (L.join R).Acts (R.size+i) d (f ▷ Y) := by
  refine ⟨show R.size+i+d ≤ L.size+R.size from by have := h.1; omega,?_⟩
  simp only [join]
  rw [← front_interval _ h.1,Category.assoc,front_action,← Category.assoc,
    tensorHom_comp_whiskerRight,h.2,whiskerRight_comp_tensorHom_assoc]

include ht in
theorem suffix (L : Layout F X) (R : Layout F Y) :
    (L.join R).Acts 0 R.size (X ◁ θ Y) := by
  have stable : R.colors ∘ endpointPerm _ (fullTwist R.size) = R.colors := by
    rw [full_pure]; rfl
  have h := (R.full t ht).2
  rw [full_interval] at h
  refine ⟨show 0+R.size ≤ L.size+R.size from by omega,?_⟩
  simp only [join]
  rw [← back_full,Category.assoc,back_action F _ _ stable,← Category.assoc,
    tensorHom_comp_whiskerLeft,h,whiskerLeft_comp_tensorHom_assoc]

end Layout
end CatLib.Frobenius.Disk
