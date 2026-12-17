/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:20:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.RepLinear
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Sums and splitting idempotents in representations of a functor of points -/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup.Rep
open CategoryTheory MonoidalCategory Limits Preadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [MonoidalPreadditive C] {G : CommMon C ⥤ GrpCat.{v}}

section Splittings
variable {X : Rep G} (p : X ⟶ X) {Y : C} (i : Y ⟶ X.V) (e : X.V ⟶ Y)
    (h : i ≫ e = 𝟙 Y) (r : e ≫ i = p.hom)

/-- Restrict a pointwise action to the image of an equivariant projector. -/
def summand : Rep G where
  V := Y
  act A g := (free A).map i ≫ X.act A g ≫ (free A).map e
  one A := by rw [X.one, Category.id_comp, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_id]
  mul A g l := by
    simp only [Category.assoc, X.mul]
    rw [← CategoryTheory.Functor.map_comp_assoc, r,
        ← Category.assoc ((free A).map p.hom), ← p.comm, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← r, Category.assoc, h, Category.comp_id]
  natural u g := by rw [change_comp, change_comp, change_map, change_map, X.natural]

/-- Splitting an idempotent on the underlying space suffices. -/
instance [IsIdempotentComplete C] : IsIdempotentComplete (Rep G) where
  idempotents_split X p hp := by
    obtain ⟨Y,i,e,h,r⟩ := IsIdempotentComplete.idempotents_split X.V p.hom
      (congrArg Hom.hom hp)
    refine ⟨summand p i e h r, ⟨i,?_⟩, ⟨e,?_⟩, Hom.ext h, Hom.ext r⟩
    · intro A g
      change ((_ ≫ X.act A g ≫ (free A).map e) ≫ (free A).map i) = _
      rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, r,
        p.comm, ← CategoryTheory.Functor.map_comp_assoc, ← r, ← Category.assoc, h,
        Category.id_comp]
    · intro A g
      change _ = _ ≫ (free A).map i ≫ X.act A g ≫ (free A).map e
      rw [← CategoryTheory.Functor.map_comp_assoc, r,
        ← Category.assoc ((free A).map p.hom), ← p.comm, Category.assoc,
        ← CategoryTheory.Functor.map_comp, ← r, Category.assoc, h, Category.comp_id]

end Splittings

section Sums
variable [HasFiniteBiproducts C] {n : ℕ} (P : Fin n → Rep G)

/-- Underlying spaces of the summands. -/
abbrev family (P : Fin n → Rep G) := fun j => (P j).V

/-- The block diagonal matrix for g acts on the underlying direct sum. -/
def blocks (A : CommMon C) (g : G.obj A) :
    (free A).obj (⨁ (family P)) ⟶ (free A).obj (⨁ (family P)) :=
  ∑ j, (free A).map (biproduct.π (family P) j) ≫ (P j).act A g ≫ (free A).map (biproduct.ι (family P) j)

theorem blocks_π (A : CommMon C) (g : G.obj A) (j : Fin n) :
    blocks P A g ≫ (free A).map (biproduct.π (family P) j) =
      (free A).map (biproduct.π (family P) j) ≫ (P j).act A g := by
  rw [blocks, sum_comp, Finset.sum_eq_single j]
  · simp [← CategoryTheory.Functor.map_comp]
  · intro i _ ne
    simp [← CategoryTheory.Functor.map_comp, biproduct.ι_π_ne _ ne]
  · simp

theorem ι_blocks (A : CommMon C) (g : G.obj A) (j : Fin n) :
    (free A).map (biproduct.ι (family P) j) ≫ blocks P A g =
      (P j).act A g ≫ (free A).map (biproduct.ι (family P) j) := by
  rw [blocks, comp_sum, Finset.sum_eq_single j]
  · rw [← CategoryTheory.Functor.map_comp_assoc, biproduct.ι_π_self,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · intro i _ ne
    rw [← CategoryTheory.Functor.map_comp_assoc, biproduct.ι_π_ne _ ne.symm]
    simp
  · simp

/-- Direct sum with its blockwise action. -/
def directSum : Rep G where
  V := ⨁ (family P)
  act := blocks P
  one A := by
    simp only [blocks, one, Category.id_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id]
  mul A g h := by
    conv_rhs => lhs; rw [blocks]
    conv_lhs => rw [blocks]
    rw [sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [(P j).mul, Category.assoc, Category.assoc, Category.assoc, ι_blocks]
  natural {A B} u g := by
    unfold blocks
    change changeAdd u _ _ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      change change u _ = _
      rw [change_comp, change_comp, change_map, change_map, (P j).natural])

/-- Equivariant direct sum inclusions and projections. -/
def sumBicone : Bicone P where
  pt := directSum P
  π j := ⟨biproduct.π (family P) j, fun A g => blocks_π P A g j⟩
  ι j := ⟨biproduct.ι (family P) j, fun A g => (ι_blocks P A g j).symm⟩
  ι_π := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl]
      exact Hom.ext (biproduct.ι_π_self (family P) i)
    · rw [dite_eq_right h]
      exact Hom.ext (biproduct.ι_π_ne (family P) h)

instance : HasFiniteBiproducts (Rep G) where
  out n := ⟨fun A => hasBiproduct_of_total (sumBicone A) (by
    apply (forget G).map_injective
    rw [CategoryTheory.Functor.map_sum]
    exact biproduct.total (f := fun j => (A j).V))⟩

end Sums
end CatLib.Supergroup.Rep
