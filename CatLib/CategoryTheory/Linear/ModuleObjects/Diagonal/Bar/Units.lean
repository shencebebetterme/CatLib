/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:11:33 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.GroupLike
public import CatLib.Algebra.Cosimplicial.Map


/-! # The inclusion of invariant units and cohomology of restriction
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

/-- Membership of a unit in the centralizer implies membership of its inverse. -/
theorem inv_mem {x : (power k H n)ˣ} (h : x.val ∈ centralizer f n) :
    x⁻¹.val ∈ centralizer f n :=
  (mem_centralizer f).mpr (fun a => ((mem_centralizer f).mp h a).units_inv_right)

/-- The inclusions on units in all degrees. -/
def embed : units (invariants f) ⟶ units (algebra k H) where
  app I := GrpCat.ofHom (Units.map (centralizer f I.len).val.toMonoidHom)
  naturality _ _ _ := rfl

theorem embed_injective (n : ℕ) : Function.Injective ((embed f).app ⦋n⦌) :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))

theorem in_embed (x : (power k H n)ˣ) :
    (∃ y, (embed f).app ⦋n⦌ y = x) ↔ x.val ∈ centralizer f n := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.val.property
  · intro h
    exact ⟨⟨⟨_,h⟩, ⟨_,inv_mem f h⟩, Subtype.ext x.val_inv, Subtype.ext x.inv_val⟩, rfl⟩

theorem invariantComm : GroupCommutativeTo 1 (units (invariants f)) :=
  CommutativeTo.units ((powerRestriction f).commutative (one_commutative (pull 𝒱 f) k))

/-- The restriction comparison on automorphisms, including their order maps. -/
def restrictGroup : GroupIso (powerGroup (pull 𝒱 f)) (units (invariants f)) :=
  let e := (unitsCoordinates (pull 𝒱 f) k).symm
  let p := (powerRestriction f).group
  { app := fun I => (e.app I).trans (p.app I)
    natural := fun g x => (p.natural g _).trans (congrArg (p.app _) (e.natural g x)) }

theorem invariantBoundary_bot :
    (boundary (invariantComm f) (m := 0) (le_refl 1)).range = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply embed_injective f 1
  have e : boundary (groupComm k H) (m := 0) (le_refl 1) ((embed f).app _ x) = 1 := by
    have t : boundary (groupComm k H) (m := 0) (le_refl 1) ((embed f).app _ x) ∈
        (boundary (groupComm k H) (m := 0) (le_refl 1)).range := ⟨_, rfl⟩
    rwa [boundary_bot, Subgroup.mem_bot] at t
  exact congrArg Subtype.val ((cycleMap_boundary (embed f) (invariantComm f) (groupComm k H)
    (le_refl 1) (le_refl 1) x).trans e)

end CatLib.ModuleObjects.Diagonal.Bar
