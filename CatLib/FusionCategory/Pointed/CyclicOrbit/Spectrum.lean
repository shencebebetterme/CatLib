/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:25:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutTransport

/-! # Spectrum of the double braiding as a braided invariant -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
variable {k : Type*} [Field k]
  {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

def LinkEigen (t : k) (X Y : C) : Prop :=
  ¬ IsIso ((doubleBraiding X Y).hom - t • 𝟙 _)

namespace LinkEigen
variable {t : k} {X Y X' Y' : C}

omit [MonoidalCategory D] [BraidedCategory D] in
private theorem through {V W : D} {f : V ⟶ V} {g : W ⟶ W} (u : V ⟶ W) [IsIso u]
    (e : f ≫ u = u ≫ g) :
    (¬ IsIso (f - t • 𝟙 _)) ↔ (¬ IsIso (g - t • 𝟙 _)) := by
  rw [← isIso_comp_right_iff (f - t • 𝟙 _) u,← isIso_comp_left_iff u (g - t • 𝟙 _),
    Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Category.comp_id,e]

theorem swap (h : LinkEigen t X Y) : LinkEigen t Y X :=
  (through (β_ X Y).hom (f := (doubleBraiding X Y).hom)
    (g := (doubleBraiding Y X).hom) (by simp [doubleBraiding])).mp h

theorem iso (h : LinkEigen t X Y) (i : X ≅ X') (j : Y ≅ Y') : LinkEigen t X' Y' :=
  (through (i.hom ⊗ₘ j.hom) (f := (doubleBraiding X Y).hom)
    (g := (doubleBraiding X' Y').hom) (by
      simp only [doubleBraiding,Iso.trans_hom,Category.assoc,braiding_naturality_assoc,
        braiding_naturality])).mp h

theorem map (h : LinkEigen t X Y) (F : C ⥤ D) [F.Braided] [F.Linear k] [F.Additive] [F.ReflectsIsomorphisms] :
    LinkEigen t (F.obj X) (F.obj Y) := by
  apply (through (μ F X Y) (μ_map_doubleBraiding F X Y).symm).mpr
  unfold LinkEigen at h
  rwa [← isIso_iff_of_reflects_iso _ F,F.map_sub,F.map_smul,F.map_id] at h

end LinkEigen
end CatLib