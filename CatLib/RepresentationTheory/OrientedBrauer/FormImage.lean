/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:51:56 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SignedForm

/-! # Transport of a nondegenerate form by a braided tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [CommRing k] {t s : k}
namespace SignedForm
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (P : SignedForm t s C) (F : C ⥤ D) [F.Braided] [F.Linear k]

omit [Preadditive D] [Linear k D] [Functor.Linear k F] in
theorem transported_pairing :
    (F.map P.self.hom ⊗ₘ 𝟙 (F.obj P.X)) ≫ μ F P.Y P.X ≫ F.map (ε_ P.X P.Y) ≫ η F =
      μ F P.X P.X ≫ F.map P.bilinear ≫ η F := by
  rw [← F.map_id P.X, μ_natural_assoc, ← F.map_comp_assoc]
  rfl

/-- A braided tensor functor preserves the dimension and the symmetry of the form. -/
def map : SignedForm t s D where
  X := F.obj P.X
  Y := F.obj P.Y
  pair := mapExactPairing F P.X P.Y
  self := F.mapIso P.self
  dimension := by
    rw [crossingClosure_map, P.dimension, F.map_smul, F.map_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η]
  symmetry := by
    change (β_ _ _).hom ≫ (F.map P.self.hom ⊗ₘ 𝟙 (F.obj P.X)) ≫ μ F _ _ ≫
      F.map (ε_ P.X P.Y) ≫ η F = s • ((F.map P.self.hom ⊗ₘ 𝟙 (F.obj P.X)) ≫ μ F _ _ ≫
      F.map (ε_ P.X P.Y) ≫ η F)
    rw [transported_pairing, ← Functor.LaxBraided.braided_assoc, ← F.map_comp_assoc,
      show (β_ P.X P.X).hom ≫ P.bilinear = _ from P.symmetry,
      F.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

theorem map_bilinear :
    (P.map F).bilinear = μ F P.X P.X ≫ F.map P.bilinear ≫ η F := transported_pairing P F

variable {F} {G : C ⥤ D} [G.Braided] [G.Linear k]

/-- The comparison component at a self-dual object is an isometry. -/
theorem map_isometry (i : F ≅ G) [h : i.hom.IsMonoidal] :
    (P.map F).Isometry (P.map G) (i.app P.X) := by
  rw [Isometry, map_bilinear, map_bilinear]
  have u : i.hom.app (𝟙_ C) ≫ η G = η F := by
    apply (cancel_epi (ε F)).mp
    rw [← Category.assoc,h.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]
  rw [Iso.app_hom, ← Category.assoc, ← h.tensor, Category.assoc, ← i.hom.naturality_assoc,u]

end SignedForm

/-- The one-strand form in the presentation with parameter s. -/
def universalForm (t s : k) : SignedForm t s (Word t (some s)) where
  X := positive t (some s)
  Y := negative t (some s)
  self := formIso t rfl
  dimension := circle t (some s)
  symmetry := signed t (σ := some s) rfl

/-- A tensor functor from the word category is determined by the
isometry class of the generating form. -/
theorem iso_of_isometry {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] {F G : Word t (some s) ⥤ D}
    [F.Braided] [G.Braided] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (i : ((universalForm t s).map F).X ≅ ((universalForm t s).map G).X)
    (hi : ((universalForm t s).map F).Isometry ((universalForm t s).map G) i) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ e.hom.app (positive t (some s)) = i.hom := by
  let P := (universalForm t s).map F
  let Q := (universalForm t s).map G
  obtain ⟨j,hj,hj'⟩ := dualIso (X := P.X) (X' := Q.X) (Y := P.Y) (Y' := Q.Y) i
  let e := compareWords F G i j
  exact iso_of_pair i j (e.cup _ _ hj) (e.cap _ _ hj') (fun _ => P.intertwine Q i hi j hj')

end CatLib.OrientedBrauer
