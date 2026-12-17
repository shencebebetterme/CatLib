/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:41:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralIntertwiner
public import CatLib.HopfAlgebra.Quantum.WeightAbelian

/-! # Subquotients and direct sums of modules with integral toral characters

On the underlying vector spaces, the composite of a weight projection
and its normalized toral binomial is natural. The full toral character
condition says exactly that each of these composites vanishes. This
condition passes through monomorphisms, epimorphisms and finite limits
and colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.HasIntegralWeights
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
  {X Y : WeightModule D}

private abbrev underlying (D : Datum k ι) :=
  WeightModule.forget D ⋙ FiniteModuleRep.forget k (Specialized D)

/-- The normalized toral binomial on a single weight component. -/
private def component (D : Datum k ι) (a : ι → ℤ) (i : ι) (t : ℕ) :
    underlying D ⟶ underlying D where
  app X := ModuleCat.ofHom (X.p.proj a) ≫ ModuleCat.ofHom (X.obj.ρ (toralBinomial D i (-a i) (t+1)))
  naturality X Y f := by
    change f.val.hom ≫ ModuleCat.ofHom (Y.p.proj a) ≫ _ =
      (ModuleCat.ofHom (X.p.proj a) ≫ _) ≫ f.val.hom
    rw [← Category.assoc, comm, Category.assoc, Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (LinearMap.ext fun y => (f.val.comm _ y).symm)

private theorem iff_component (X : WeightModule D) :
    X.HasIntegralWeights ↔ ∀ a i t, (component D a i t).app X = 0 := by
  constructor
  · intro h a i t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : X.p.proj a (X.p.proj a x) = X.p.proj a x := by
      have e := X.p.projectors.apply_of_mem (b := a) (x := X.p.proj a x) ⟨x,rfl⟩ a
      rw [ite_eq_left rfl] at e
      exact e
    exact (h a _ hx).normalized i t
  · intro h a x hx
    refine ⟨hx, fun i t => ?_⟩
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h a i t)) x
    change X.obj.ρ _ (X.p.proj a x) = 0 at e
    rwa [hx] at e

theorem of_mono (hy : Y.HasIntegralWeights) (f : X ⟶ Y) [Mono f] : X.HasIntegralWeights := by
  refine (iff_component X).mpr fun a i t => ?_
  apply (cancel_mono ((underlying D).map f)).mp
  rw [← NatTrans.naturality, (iff_component Y).mp hy, comp_zero, zero_comp]

theorem of_epi (hx : X.HasIntegralWeights) (f : X ⟶ Y) [Epi f] : Y.HasIntegralWeights := by
  refine (iff_component Y).mpr fun a i t => ?_
  apply (cancel_epi ((underlying D).map f)).mp
  rw [NatTrans.naturality, (iff_component X).mp hx, comp_zero, zero_comp]

theorem subobject (hx : X.HasIntegralWeights) (S : Subobject X) :
    (S : WeightModule D).HasIntegralWeights := hx.of_mono S.arrow

theorem quotient (hx : X.HasIntegralWeights) (S : Subobject X) :
    (cokernel S.arrow).HasIntegralWeights := hx.of_epi (cokernel.π S.arrow)

theorem of_iso (hx : X.HasIntegralWeights) (e : X ≅ Y) : Y.HasIntegralWeights :=
  hx.of_epi e.hom

section Diagrams
variable {J : Type} [SmallCategory J] [FinCategory J] {F : J ⥤ WeightModule D}

theorem of_isLimit {c : Cone F} (hl : IsLimit c) (h : ∀ j, (F.obj j).HasIntegralWeights) :
    c.pt.HasIntegralWeights := by
  refine (iff_component _).mpr fun a i t => ?_
  apply (isLimitOfPreserves (underlying D) hl).hom_ext
  intro j
  change _ ≫ (underlying D).map (c.π.app j) = _ ≫ (underlying D).map (c.π.app j)
  rw [← NatTrans.naturality, (iff_component _).mp (h j), comp_zero, zero_comp]

theorem of_isColimit {c : Cocone F} (hl : IsColimit c) (h : ∀ j, (F.obj j).HasIntegralWeights) :
    c.pt.HasIntegralWeights := by
  refine (iff_component _).mpr fun a i t => ?_
  apply (isColimitOfPreserves (underlying D) hl).hom_ext
  intro j
  change (underlying D).map (c.ι.app j) ≫ _ = (underlying D).map (c.ι.app j) ≫ _
  refine ((component D a i t).naturality (c.ι.app j)).trans ?_
  rw [(iff_component _).mp (h j), comp_zero, zero_comp]

theorem limit (F : J ⥤ WeightModule D) [HasLimit F] (h : ∀ j, (F.obj j).HasIntegralWeights) :
    (Limits.limit F).HasIntegralWeights := of_isLimit (Limits.limit.isLimit F) h

theorem colimit (F : J ⥤ WeightModule D) [HasColimit F] (h : ∀ j, (F.obj j).HasIntegralWeights) :
    (Limits.colimit F).HasIntegralWeights := of_isColimit (Limits.colimit.isColimit F) h

end Diagrams

theorem biproduct {J : Type} [Fintype J] (f : J → WeightModule D) [HasBiproduct f]
    (h : ∀ j, (f j).HasIntegralWeights) : (⨁ f).HasIntegralWeights :=
  of_isLimit (Limits.biproduct.isLimit f) (fun j => h j.as)

theorem biprod (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights) :
    (X ⊞ Y).HasIntegralWeights := by
  refine (iff_component _).mpr fun a i t => ?_
  let G := underlying D
  have e := congrArg G.map (Limits.biprod.total (X := X) (Y := Y))
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, G.map_id] at e
  rw [← Category.comp_id ((component D a i t).app (X ⊞ Y)), ← e, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, ← NatTrans.naturality, ← NatTrans.naturality,
    (iff_component _).mp hx, (iff_component _).mp hy]
  simp

end CatLib.QuantumGroup.Lusztig.WeightModule.HasIntegralWeights
