/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
/-
The finite supergroup of a category of representations is unique.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.KLinear
public import CatLib.CategoryTheory.Bicategory.TwoCore
public import CatLib.CategoryTheory.Bicategory.PointwiseEquivalence
public import CatLib.CategoryTheory.Bicategory.TensorSquares
public import CatLib.TwoCategory.EmergentFermions.Deligne.SuperFibre
public import CatLib.TwoCategory.EmergentFermions.Supergroup.GroupHom
public import CatLib.TwoCategory.EmergentFermions.Supergroup.SignedTrace
public import CatLib.TwoCategory.UnitEnd
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Units
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Finite.Prod
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # Uniqueness of the supergroup of point particles -/

open CategoryTheory MonoidalCategory Bicategory TensorProduct CatLib.TensorCategory CatLib.TwoCategory
open Functor.LaxMonoidal

universe w' w v' u'

namespace CatLib.HigherCategory.EmergentFermions

variable {k : Type w} [Field k] [CharZero k] {G H : Type w} [Group G] [Group H] {u : G} {v : H}

/-- A functor that respects the signed flips and the parities respects the flips. -/
theorem map_braiding_of_superBraiding {hu : u ∈ Subgroup.center G} {hv : v ∈ Subgroup.center H}
    (hu2 : u * u = 1) (F : FDRep k G ⥤ FDRep k H) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ μ F Y X)
    (hp : ∀ X, F.map (FDRep.parity u hu X) = FDRep.parity v hv (F.obj X)) (X Y : FDRep k G) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  have h1 : ∀ {K : Type w} [Group K] (w : K) (hw : w ∈ Subgroup.center K) (X Y : FDRep k K),
      FDRep.superBraiding w hw X Y =
        signTwist k (FDRep.parity w hw X) (FDRep.parity w hw Y) ≫ (β_ X Y).hom :=
    fun w hw X Y => (Linear.smul_comp _ _ _ _ _ _).symm
  have h2 := hF X Y
  rw [h1, h1, F.map_comp, ← Category.assoc, μ_comp_map_signTwist, hp, hp, Category.assoc,
    Category.assoc] at h2
  have h3 : signTwist k (FDRep.parity v hv (F.obj X)) (FDRep.parity v hv (F.obj Y)) ≫
      signTwist k (FDRep.parity v hv (F.obj X)) (FDRep.parity v hv (F.obj Y)) = 𝟙 _ := by
    rw [← hp, ← hp]
    exact signTwist_comp_self _ _ (by rw [← F.map_comp, parity_comp_self u hu hu2, F.map_id])
      (by rw [← F.map_comp, parity_comp_self u hu hu2, F.map_id])
  have h4 := congrArg
    (signTwist k (FDRep.parity v hv (F.obj X)) (FDRep.parity v hv (F.obj Y)) ≫ ·) h2
  simp only [← Category.assoc] at h4
  simpa [h3] using h4

variable [IsAlgClosed k] [Finite G] [Finite H]

/-- An equivalence of categories of representations that respects the signed flips comes from an
isomorphism of the groups with their central elements. -/
theorem exists_mulEquiv {hu : u ∈ Subgroup.center G} {hv : v ∈ Subgroup.center H}
    (hu2 : u * u = 1) (hv2 : v * v = 1) (F : FDRep k G ⥤ FDRep k H) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.IsEquivalence] (F' : FDRep k H ⥤ FDRep k G) [F'.Monoidal] [F'.Additive]
    [F'.Linear k] [F'.IsEquivalence] (i : F ⋙ F' ≅ 𝟭 _) (i' : F' ⋙ F ≅ 𝟭 _)
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ μ F Y X)
    (hF' : ∀ X Y, μ F' X Y ≫ F'.map (FDRep.superBraiding v hv X Y) =
      FDRep.superBraiding u hu (F'.obj X) (F'.obj Y) ≫ μ F' Y X) :
    ∃ φ : G ≃* H, φ u = v := by
  have hi : ∀ {K : Type w} [Group K] {X Y : FDRep k K} (_ : X ≅ Y),
      Module.finrank k X = Module.finrank k Y := fun j => (FDRep.isoToLinearEquiv j).finrank_eq
  have h1 := fun X => (map_parity hu2 hv2 F hF X).2 (le_antisymm
    ((map_parity hv2 hu2 F' hF' (F.obj X)).1.trans (hi (i.app X)).le) (map_parity hu2 hv2 F hF X).1)
  have h2 := fun X => (map_parity hv2 hu2 F' hF' X).2 (le_antisymm
    ((map_parity hu2 hv2 F hF (F'.obj X)).1.trans (hi (i'.app X)).le)
    (map_parity hv2 hu2 F' hF' X).1)
  obtain ⟨φ, hφ, hφv⟩ := exists_injective_hom F (map_braiding_of_superBraiding hu2 F hF h1) h1
  obtain ⟨ψ, hψ, -⟩ := exists_injective_hom F' (map_braiding_of_superBraiding hv2 F' hF' h2) h2
  refine ⟨(MulEquiv.ofBijective φ
    (hφ.bijective_of_nat_card_le (Nat.card_le_card_of_injective ψ hψ))).symm, ?_⟩
  rw [MulEquiv.symm_apply_eq]
  exact hφv.symm

section Braided

variable [hu : Fact (u ∈ Subgroup.center G)] [hu2 : Fact (u ^ 2 = 1)]
  [hv : Fact (v ∈ Subgroup.center H)] [hv2 : Fact (v ^ 2 = 1)]

/-- A braided linear equivalence `Rep(G, u) ≌ Rep(H, v)` gives an isomorphism of groups that takes
`u` to `v`. -/
theorem exists_mulEquiv_of_braided (e : FDRep.Super k G u ≌ FDRep.Super k H v)
    [e.functor.Braided] [e.functor.Additive] [e.functor.Linear k] : ∃ φ : G ≃* H, φ u = v := by
  let _ := CatLib.inverseBraided e
  have h1 := fun X Y => Functor.LaxBraided.braided (F := e.functor) X Y
  have h2 := fun X Y => Functor.LaxBraided.braided (F := e.inverse) X Y
  have h3 : e.functor.IsEquivalence := inferInstance
  have h4 : e.inverse.IsEquivalence := inferInstance
  let i : e.functor.Monoidal := inferInstance
  let i' : e.inverse.Monoidal := inferInstance
  exact @exists_mulEquiv k _ _ G H _ _ u v _ _ _ hu.out hv.out ((pow_two u).symm.trans hu2.out)
    ((pow_two v).symm.trans hv2.out) e.functor i ‹_› ‹_› h3 e.inverse i' e.inverse_additive
    (e.inverseLinear k) h4 e.unitIso.symm e.counitIso h1 h2

/-- A braided linear category is equivalent to `Rep(G, u)` for at most one group `G` with a central
element `u` of order at most two. -/
theorem exists_mulEquiv_of_equivalence {C : Type u'} [Category.{v'} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (e : C ≌ FDRep.Super k G u)
    [e.functor.Monoidal] [e.functor.Linear k] (d : C ≌ FDRep.Super k H v) [d.functor.Monoidal]
    [d.functor.Linear k]
    (he : ∀ X Y, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom = (β_ _ _).hom ≫ μ e.functor Y X)
    (hd : ∀ X Y, μ d.functor X Y ≫ d.functor.map (β_ X Y).hom = (β_ _ _).hom ≫ μ d.functor Y X) :
    ∃ φ : G ≃* H, φ u = v := by
  let _ : e.functor.Braided := { braided := he }
  let _ : d.functor.Braided := { braided := hd }
  have h1 : ∀ {K : Type w} [Group K] (w : K) (j : C ≌ FDRep.Super k K w), j.functor.Additive :=
    fun w j =>
      have : Limits.HasBinaryProducts (FDRep.Super k _ w) :=
        inferInstanceAs (Limits.HasBinaryProducts (FDRep k _))
      have : j.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
      inferInstanceAs j.symm.inverse.Additive
  have : e.functor.Additive := h1 u e
  have : d.functor.Additive := h1 v d
  let _ := CatLib.inverseBraided e
  have : e.inverse.Linear k := e.inverseLinear k
  have : (e.symm.trans d).functor.Additive := inferInstanceAs (e.inverse ⋙ d.functor).Additive
  have : (e.symm.trans d).functor.Linear k := inferInstanceAs ((e.inverse ⋙ d.functor).Linear k)
  let i : (e.inverse ⋙ d.functor).Braided := inferInstance
  let _ : (e.symm.trans d).functor.Braided := i
  exact exists_mulEquiv_of_braided (e.symm.trans d)

end Braided

end CatLib.HigherCategory.EmergentFermions
