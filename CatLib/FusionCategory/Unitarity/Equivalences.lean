/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:57:32 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Normalization

/-! # Unitary models for monoidal equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

open UnitaryMonoidalCategory Functor.Monoidal

/-- For a dagger functor it suffices to test the binary comparison maps. -/
theorem of_tensor (F : C ⥤ D) [F.Monoidal] (h : PreservesDagger F)
    (t : ∀ X Y : C, IsCoisometry (μ F X Y)) : IsUnitary F := by
  have u (X Y : C) : dagger (μ F X Y) = δ F X Y :=
    IsCoisometry.unitary (e := μIso F X Y) (t X Y)
  refine ⟨h,?_,u⟩
  let X := 𝟙_ C
  let := FusionCategory.simpleUnit (C := D) ℂ
  have nz : ¬ Limits.IsZero (F.obj X) := fun z =>
    id_nonzero (𝟙_ D) ((z.of_iso (εIso F)).eq_zero_of_src _)
  let := faithful_tensorLeft_of_nonzero ℂ _ nz
  apply (tensorLeft (F.obj X)).map_injective
  have p := congrArg dagger (Functor.LaxMonoidal.right_unitality F X)
  rw [rightUnitor_unitary,Functor.OplaxMonoidal.oplax_right_unitality,
    DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,dagger_whiskerLeft,u,
    ← h,rightUnitor_unitary,Category.assoc,cancel_epi,cancel_epi] at p
  exact p.symm

private theorem correct (G : C ⥤ D) [G.Monoidal] [G.Full] [G.Faithful]
    [G.Additive] [G.Linear ℂ] (h : PreservesDagger G) :
    ∃ b : G ≅ G, ∀ X Y : C, IsCoisometry
      ((b.inv.app X ⊗ₘ b.inv.app Y) ≫ μ G X Y ≫ b.hom.app (X ⊗ Y)) := by
  obtain ⟨a,ha⟩ := normalize h
  let b : G ≅ G := G.leftUnitor.symm ≪≫ Functor.isoWhiskerRight a.asIso.symm G ≪≫ G.leftUnitor
  have bin (X : C) : b.inv.app X = G.map (a.asIso.hom.app X) := by simp [b]
  have bh (X : C) : b.hom.app X = G.map (a.asIso.inv.app X) := by simp [b]
  refine ⟨b,fun X Y => ?_⟩
  rw [bin,bin,bh]
  erw [μ_natural_assoc G (a.asIso.hom.app X) (a.asIso.hom.app Y),← G.map_comp]
  exact ha X Y

/-- A fully faithful linear tensor functor has a unitary model. -/
theorem unitary_model (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]
    [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (i : F ≅ G), letI := transport i
                              IsUnitary G := by
  obtain ⟨G,i,h⟩ := dagger_model F (IsMultifusionCategory.semisimple (k := ℂ))
  let := Functor.Full.of_iso i
  let := Functor.Faithful.of_iso i
  let := Functor.additive_of_iso i
  let := Functor.linear_of_iso ℂ i
  let m := transport i
  obtain ⟨b,hb⟩ := correct G h
  refine ⟨G,i ≪≫ b,?_⟩
  let m' := transport (i ≪≫ b)
  apply of_tensor G h
  intro X Y
  have p := hb X Y
  rw [transport_μ i] at p
  rw [transport_μ (i ≪≫ b)]
  simpa only [Iso.trans_hom,Iso.trans_inv,NatTrans.comp_app,← tensorHom_comp_tensorHom,
    Category.assoc] using p

/-- Reutter, Theorem 1. The isomorphism intertwines both monoidal structures. -/
theorem equivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_m : G.Monoidal) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,i,h⟩ := unitary_model F
  let := Functor.additive_of_iso i
  exact ⟨G,transport i,i,Functor.isEquivalence_of_iso i,inferInstance,Functor.linear_of_iso ℂ i,
    natTransIsMonoidal_of_transport i,h⟩

/-- Reutter, Theorem 5. Transport along the comparison also preserves braiding. -/
theorem braided_equivalence [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_m : G.Braided) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,m,i,e,t,l,b,h⟩ := equivalence F
  let u : G.Braided := { m, Functor.LaxBraided.ofNatIso i with }
  exact ⟨G,u,i,e,t,l,b,h⟩

end CatLib.Unitary
