/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:16:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayoutAction

/-! # From complements for categorical twists to complements on group restrictions -/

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


open Sphere Cuts Boundary Representation
namespace Slots

variable {J : Type*} (D : J → C) (t : BraidingTwist C) (z : List J)
    (R : Layout F Y) (L : ∀ j, Layout F (D j))

/-- Leave the exterior word unchanged. -/
def family (Y : C) : Set (Module.End ℂ (Module.Dual ℂ (𝟙_ C ⟶ obj D z ⊗ Y))) :=
  {f | ∃ g, Turn D t z g ∧ f = (column (g ▷ Y)).dualMap}

variable (r : ℕ) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (l : List (Packet I)) {k : ℕ} (e : Fin k → I)

def packed := (pack F l).join (single F ⟨k,e⟩)

local notation "B" => packed (F := F) l e
local notation "T" => points k (l.map Sigma.fst)
local notation "P" => obj (label F) l

instance packed_iso : IsIso (B).map := by
  let := pack_iso F l
  let : IsIso (single F ⟨k,e⟩).map := inferInstanceAs (IsIso (𝟙 (word F e)))
  exact Layout.isIso_join _ _

include ht in
theorem generator (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (h : i < j) :
    ∃ g, Turn (label F) t l g ∧ (B).Acts i (j-i) (g ▷ word F e) := by
  obtain ⟨x,hx,rfl⟩ := (mem_points_iff F l k i).mp hi
  obtain ⟨y,hy,rfl⟩ := (mem_points_iff F l k j).mp hj
  obtain ⟨g,hg,ha⟩ := act_of_offsets (label F) (single F) t ht l hx hy (by omega)
  rw [Nat.add_sub_add_left]
  exact ⟨g,hg,ha.front (single F ⟨k,e⟩)⟩

include ht in
theorem from_turn (g : P ⟶ P) (hg : Turn (label F) t l g) :
    ∃ i ∈ T, ∃ d, i+d ∈ T ∧ (B).Acts i d (g ▷ word F e) := by
  obtain ⟨x,y,hx,hy,hxy,h⟩ := offsets_of_turn (label F) (single F) t ht hg
  refine ⟨k+x,(mem_points_iff F _ _ _).mpr ⟨x,hx,rfl⟩,y-x,
    (mem_points_iff F _ _ _).mpr ⟨y,hy,by omega⟩,h.front (single F ⟨k,e⟩)⟩

include ht in
theorem packed_semisimple {w : Fin (B).size → I} (a : GroupOn (B).size)
    (ha : w ∘ endpointPerm _ a = (B).colors)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    (hs : SplitFamily (family (label F) t l (word F e))) :
    IsSemisimpleRepresentation (σ.dual.comp (moving r w a T).subtype) := by
  refine split_on_generators σ.dual _ _ ((B).arrange a ha).dualMap hs ?_ ?_
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨i,hi,d,hd,h⟩ := from_turn t ht l e g hg
    refine ⟨loop r w a i (i+d),?_,Layout.dual_interval r B a ha σ act h⟩
    by_cases z : d = 0
    · subst d
      simp [loop,between]
    exact Subgroup.subset_closure ⟨i,hi,i+d,hd,by omega,rfl⟩
  · rintro _ ⟨i,hi,j,hj,hij,rfl⟩
    obtain ⟨g,hg,h⟩ := generator t ht l e i j hi hj hij
    refine ⟨_,⟨g,hg,rfl⟩,?_⟩
    have eq := Layout.dual_interval r B a ha σ act h
    rw [Nat.add_sub_of_le hij.le] at eq
    exact eq

end Slots
end CatLib.Frobenius.Disk
