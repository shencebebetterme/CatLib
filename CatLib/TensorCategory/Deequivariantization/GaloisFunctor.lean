/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:35:05 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Galois
public import CatLib.TensorCategory.Module.SeparableFunctor

/-! # Transport of Galois algebras

For an additive tensor functor `F`, the canonical map for `F(A)` is
`F(A) ⊗ F(A) ≅ F(A ⊗ A) → F(⨁ g, A) ≅ ⨁ g, F(A)`. In particular, a
Galois algebra stays Galois, without any assumption of faithfulness.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D G : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [Group G] (F : C ⥤ D) [F.Monoidal] (A : Mon C) (ρ : G →* End A)

/-- Apply `F` to a group action by algebra endomorphisms. -/
abbrev mapAction : G →* End (F.mapMon.obj A) :=
  (F.mapMon.mapEnd A).comp ρ

/-- Since `𝟙 ≅ F(𝟙)`, a split unit stays split. -/
theorem isSplitMono_map_one [IsSplitMono η[A.X]] :
    IsSplitMono η[(F.mapMon.obj A).X] := by
  change IsSplitMono (ε F ≫ F.map η[A.X])
  infer_instance

variable [Abelian C] [Abelian D] [Finite G] [F.Additive]

-- Mathlib's `PreservesFiniteBiproducts` only supplies this for `G : Type 0`.
local instance preserves (v : G → C) : PreservesBiproduct v F := by
  let := Fintype.ofFinite G
  exact ⟨fun hb => ⟨isBilimitOfTotal _ (by
    simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
    erw [← F.map_sum, ← F.map_id, IsBilimit.total hb])⟩⟩

/-- The canonical Galois map commutes with the tensor and biproduct comparisons of `F`. -/
theorem canonicalMap_map :
    canonicalMap (F.mapMon.obj A) (mapAction F A ρ) =
      Functor.LaxMonoidal.μ F A.X A.X ≫ F.map (canonicalMap A ρ) ≫
        (F.mapBiproduct (fun _ : G => A.X)).hom := by
  apply biproduct.hom_ext
  intro g
  rw [canonicalMap_π]
  change F.obj A.X ◁ F.map (actHom A ρ g) ≫
    Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] =
    (_ ≫ _ ≫ F.biproductComparison (fun _ : G => A.X)) ≫
      biproduct.π (F.obj ∘ (fun _ : G => A.X)) g
  rw [Category.assoc, Category.assoc, F.biproductComparison_π, ← F.map_comp,
    canonicalMap_π, F.map_comp, μ_natural_right_assoc]

/-- If `A ⊗ A ≅ ⨁ g, A` by the Galois map, the same holds for `F(A)`. -/
theorem isIso_canonicalMap_map [IsIso (canonicalMap A ρ)] :
    IsIso (canonicalMap (F.mapMon.obj A) (mapAction F A ρ)) := by
  rw [canonicalMap_map]
  infer_instance

end CatLib.GaloisAlgebra
