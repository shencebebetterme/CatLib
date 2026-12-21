/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:06:49 +08:00
-/
module

public import CatLib.Models.GradedVec.Coarsen
public import CatLib.Models.GradedVec.Bicyclic
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # A strongly graded tensor category without homogeneous units

Galindo, Lemma 3.1. For the parity map on the bicyclic monoid, both
components factor the unit but the odd component has no invertible object.
-/
@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory Category Limits MonoidalCategory
open scoped Classical ZeroObject
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable (k : Type u) [Field k] {A : Type u} [Monoid A] {G : Type*} [Group G] (p : A →* G)

theorem strong_of_factor (t : ∀ g, ∃ a b, p a = g ∧ p b = g⁻¹ ∧ a*b = 1) :
    (coarsen k p).Strong := by
  intro g
  obtain ⟨a,b,rfl,h,e⟩ := t g
  exact ⟨line k a,line k b,line_cut k p a,by rw [← h]; exact line_cut k p b,
    ⟨lineTensorIso k a b ≪≫ eqToIso (by rw [e]) ≪≫ lineUnitIso k A⟩⟩

theorem unit_of_lines {a b : A} {X Y : GradedVec k A} (x : line k a ≅ X) (y : line k b ≅ Y)
    (e : X ⊗ Y ≅ 𝟙_ (GradedVec k A)) : a*b = 1 := by
  apply (simpleClassEquiv k (G := A)).injective
  exact SimpleClass.of_eq_iff.mpr ⟨(lineTensorIso k a b).symm ≪≫ (x ⊗ᵢ y) ≪≫ e ≪≫
    (lineUnitIso k A).symm⟩

theorem unit_of_invertible {g : G} {X : GradedVec k A} (d : (coarsen k p).grade g X)
    (t : IsTensorInvertible X) : ∃ a, p a = g ∧ IsUnit a := by
  let : Simple (𝟙_ (GradedVec k A)) := Simple.of_iso (lineUnitIso k A).symm
  have := t.simple
  obtain ⟨a,⟨x⟩⟩ := line_iso_simple k X
  obtain ⟨Y,⟨e⟩,⟨f⟩⟩ := t
  have := (show IsTensorInvertible Y from ⟨X,⟨f⟩,⟨e⟩⟩).simple
  obtain ⟨b,⟨y⟩⟩ := line_iso_simple k Y
  refine ⟨a,?_,⟨⟨a,b,unit_of_lines k x y e,unit_of_lines k y x f⟩,rfl⟩⟩
  by_contra h
  have q : (coarsen k p).grade (p a) X :=
    ((coarsen k p).grade (p a)).prop_of_iso x (line_cut k p a)
  exact id_nonzero X ((coarsen k p).disjoint q d h (𝟙 X))

end CatLib.GradedVec

namespace CatLib.Bicyclic
open CategoryTheory MonoidalCategory GradedVec
variable (k : Type) [Field k]

theorem counterexample :
    RingCategory k (GradedVec k Bicyclic) ∧
    (coarsen k degree).Products ∧ ¬ (coarsen k degree).Crossed := by
  refine ⟨inferInstance,(strong_of_factor k degree factor).products,?_⟩
  intro h
  obtain ⟨X,d,t⟩ := h odd
  obtain ⟨a,v,⟨b,rfl⟩⟩ := unit_of_invertible k degree d t
  have u : b.val = 1 := unit b.val_inv b.inv_val
  rw [u,map_one] at v
  exact (show (1 : Parity) ≠ odd by decide) v

end CatLib.Bicyclic
