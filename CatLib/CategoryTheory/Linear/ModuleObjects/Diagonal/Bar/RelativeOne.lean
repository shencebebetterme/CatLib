/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Units


/-! # The grouplikes centralizing the image of a bialgebra map
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
variable {G : Type*} [Ring G] [Bialgebra k G] (f : G →ₐc[k] H)
open SimplexCategory Simplicial CatLib.Cosimplicial
variable {l m n : ℕ}

theorem unary_invariant (a : H) :
    unary k H a ∈ centralizer f 1 ↔ ∀ b, Commute (f b) a := by
  rw [mem_centralizer]
  refine forall_congr' fun b => ?_
  rw [diagonal_one]
  exact ⟨fun h => (unary k H).injective
    ((map_mul (unary k H) _ _).trans (h.eq.trans (map_mul (unary k H) _ _).symm)), fun h => h.map (unary k H)⟩

/-- Read off the value of an invariant unary cocycle. -/
def underlying :
    cycles (invariantComm f) (m := 1) (le_refl 1) →* Hˣ :=
  (unaryUnit k H).symm.toMonoidHom.comp (((embed f).app ⦋1⦌).hom.comp
    (cycles (invariantComm f) (m := 1) (le_refl 1)).subtype)

theorem underlying_injective : Function.Injective (underlying f) := by
  intro x y h
  exact Subtype.ext (embed_injective f 1 ((unaryUnit k H).symm.injective h))

/-- The subgroup of invertible grouplikes centralizing the full image. -/
def relativeGroupLikes := (underlying f).range

theorem mem_relativeGroupLikes (a : Hˣ) :
    a ∈ relativeGroupLikes f ↔ IsGroupLikeElem k a.val ∧ ∀ b, Commute (f b) a.val := by
  rw [← unary_cycle, ← unary_invariant, relativeGroupLikes, MonoidHom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    have e : unaryUnit k H (underlying f x) = (embed f).app ⦋1⦌ x.val :=
      (unaryUnit k H).apply_symm_apply _
    refine ⟨e.symm ▸ map_cycle (embed f) x.property, ?_⟩
    change (unaryUnit k H (underlying f x) : (power k H 1)ˣ).val ∈ centralizer f 1
    rw [e]
    exact x.val.val.property
  · rintro ⟨h,p⟩
    obtain ⟨y,hy⟩ := (in_embed f (n := 1) (unaryUnit k H a)).mpr p
    rw [← hy] at h
    exact ⟨⟨y, (map_cycle_iff (embed f) (embed_injective f 2) y).mp h⟩,
      (unaryUnit k H).symm_apply_eq.mpr hy⟩

def relativeOne :
    CohomologyGroup (invariantComm f) (m := 0) (le_refl 1) ≃* relativeGroupLikes f :=
  (QuotientGroup.quotientMulEquivOfEq (invariantBoundary_bot f)).trans
    (QuotientGroup.quotientBot.trans (MulEquiv.ofBijective (underlying f).rangeRestrict
      ⟨fun _ _ h => underlying_injective f (congrArg Subtype.val h),
        fun y => by obtain ⟨x,h⟩ := y.property; exact ⟨x,Subtype.ext h⟩⟩))

/-- The first cohomology of the restriction functor. -/
def restrictHOne :
    CohomologyGroup (group_one_commutative (pull 𝒱 f)) (m := 0) (le_refl 1) ≃*
      relativeGroupLikes f :=
  ((restrictGroup f).quotient (group_one_commutative (pull 𝒱 f)) (invariantComm f)
    (m := 0) (le_refl 1) (le_refl 1)).trans (relativeOne f)

/-- For the identity we recover the grouplikes in the center of H. -/
abbrev identityHOne (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    CohomologyGroup (group_one_commutative (𝟭 (Modules k H))) (m := 0) (le_refl 1) ≃*
      relativeGroupLikes (BialgHom.id k H) := restrictHOne (BialgHom.id k H)

end CatLib.ModuleObjects.Diagonal.Bar
