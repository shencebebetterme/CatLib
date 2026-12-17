/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:09:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskLayout
public import CatLib.FusionCategory.Frobenius.SphereTwist

/-! # Full twists on a pair of disks, with or without a prefix -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type*} [Fintype I] (F : I → C) {n m l j : ℕ}
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)
local notation "A" => word F a
local notation "B" => word F b
local notation "D" => word F d
local notation "E" => word F e
local notation "θ" => t.θ.hom.app

/-- Last m of r strands. -/
def lastFull (m r : ℕ) : GroupOn r :=
  if h : m ≤ r then
    cast (congrArg GroupOn (Nat.sub_add_cancel h)) (back (r-m) m (fullTwist m))
  else 1

theorem lastFull_eq (n m : ℕ) : lastFull m (n+m) = back n m (fullTwist m) := by
  unfold lastFull
  rw [dite_eq_left (by omega)]
  have cast_eq (u : ℕ) (h : u = n) (p : u+m = n+m) :
      cast (congrArg GroupOn p) (back u m (fullTwist m)) = back n m (fullTwist m) := by
    subst u
    rfl
  exact cast_eq _ (by omega) (by omega)

include ht in
theorem full_block : block F a a (fullTwist n) = θ A := by
  change incl F a ≫ BraidPadding.move (⨁ F) (fullTwist n) ≫ proj F a = _
  rw [BraidPadding.twist_free_full t _ ht,← natural_twist,← Category.assoc,incl_proj,
    Category.id_comp]

variable {F} {X : C}

def Follows (L : Layout F X) (g : GroupOn L.size) (s : X ⟶ X) : Prop :=
  L.colors ∘ endpointPerm _ g = L.colors ∧
    L.map ≫ block F L.colors L.colors g = s ≫ L.map

def Layout.more (L : Layout F X) (b : Fin m → I) : Layout F (X ⊗ word F b) :=
  ⟨_,concat L.colors b,L.map ▷ word F b ≫ (concatIso F L.colors b).hom⟩

theorem Follows.more {L : Layout F X} {g : GroupOn L.size} {s : X ⟶ X}
    (h : Follows L g s) (b : Fin m → I) :
    Follows (L.more b) (front L.size m g) (s ▷ word F b) := by
  obtain ⟨hc,he⟩ := h
  refine ⟨(match_front _ _ _).trans (congrArg (fun w => concat w b) hc),?_⟩
  simp only [Layout.more]
  rw [Category.assoc,front_action,← Category.assoc,← comp_whiskerRight,
    he,comp_whiskerRight,Category.assoc]

variable (F)

def pairLayout : Layout F (A ⊗ B) :=
  ⟨_,concat a b,(concatIso F a b).hom⟩

include ht in
theorem pair_action : Follows (pairLayout F a b) (fullTwist (n+m)) (θ (A ⊗ B)) := by
  constructor
  · change concat a b ∘ endpointPerm _ (fullTwist (n+m)) = concat a b
    rw [full_pure]; rfl
  · simp only [pairLayout]
    rw [full_block F t ht,natural_twist]

include ht in
theorem suffix_action : Follows (leftLayout F a b d) (lastFull (m+l) (n+m+l))
    ((α_ A B D).hom ≫ A ◁ θ (B ⊗ D) ≫ (α_ A B D).inv) := by
  let p (L : Layout F ((A ⊗ B) ⊗ D)) := Follows L (lastFull (m+l) L.size)
    ((α_ A B D).hom ≫ A ◁ θ (B ⊗ D) ≫ (α_ A B D).inv)
  change p (leftLayout F a b d)
  rw [layouts]
  have hf : concat b d ∘ endpointPerm _ (fullTwist (m+l)) = concat b d := by rw [full_pure]; rfl
  have he : (concatIso F b d).hom ≫ block F (concat b d) (concat b d) (fullTwist (m+l)) =
      θ (B ⊗ D) ≫ (concatIso F b d).hom := (pair_action F t ht b d).2
  simp only [p,rightLayout,Follows,lastFull_eq]
  refine ⟨(match_back a (concat b d) _).trans (congrArg (concat a) hf),?_⟩
  rw [Category.assoc,Category.assoc,back_action F a _ hf,← Category.assoc (A ◁ _),
    ← whiskerLeft_comp,he,whiskerLeft_comp,Category.assoc,Category.assoc,
    Category.assoc,Iso.inv_hom_id_assoc]

end CatLib.Frobenius.Disk
