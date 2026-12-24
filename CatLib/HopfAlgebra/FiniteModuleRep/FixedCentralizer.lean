/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:12:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Conjugation

/-! # Morphisms from the unit as the centralizer of a representation
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
variable {A : Type u} [Ring A] [Algebra k A]
  (W : FiniteModuleRep k H) (e : W.V ≃ₗ[k] A) (D : H →ₐ[k] A)
namespace IsConjugation
variable {k H W e D} (h : IsConjugation k H W e D)

local notation "Z" => Subalgebra.centralizer k (Set.range D)
local notation "J" => FiniteModuleRep.unit k H

include h
theorem mem (f : J ⟶ W) : e (f.hom.hom (1 : k)) ∈ Z := by
  apply (h.invariant_iff _).mp
  intro b
  exact (f.comm b (1 : k)).symm.trans (map_smul f.hom.hom (counit (R := k) b) (1 : k))

/-- The linear map of evaluation at one, with the centralizer as codomain. -/
def evaluation : (J ⟶ W) →ₗ[k] Z where
  toFun f := ⟨_, h.mem f⟩
  map_add' f g := Subtype.ext (map_add e (f.hom.hom (1 : k)) (g.hom.hom (1 : k)))
  map_smul' s f := Subtype.ext (map_smul e s (f.hom.hom (1 : k)))

theorem bijective : Function.Bijective h.evaluation := by
  constructor
  · intro f g hfg
    have h₁ : f.hom.hom (1 : k) = g.hom.hom (1 : k) := e.injective (congrArg Subtype.val hfg)
    apply Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change k at s
    rw [← mul_one s]
    exact (map_smul f.hom.hom s (1 : k)).trans
      ((congrArg (s • ·) h₁).trans (map_smul g.hom.hom s (1 : k)).symm)
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := e.surjective x
    have hw := (h.invariant_iff w).mpr hx
    refine ⟨⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k W.V w), ?_⟩, ?_⟩
    · intro b s
      change k at s
      change (counit (R := k) b * (s : k)) • w = W.ρ b (s • w)
      rw [map_smul, hw, mul_comm, mul_smul]
    · exact Subtype.ext (congrArg e (one_smul k w))

/-- The centralizer may be taken in an arbitrary target algebra. -/
def centralizerEquiv : (J ⟶ W) ≃ₗ[k] Z :=
  LinearEquiv.ofBijective h.evaluation h.bijective

theorem centralizerEquiv_apply (f : J ⟶ W) :
    (h.centralizerEquiv f).val = e (f.hom.hom (1 : k)) := rfl

end IsConjugation

end CatLib.FiniteModuleRep
