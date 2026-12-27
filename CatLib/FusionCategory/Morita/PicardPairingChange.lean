/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:42:34 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardInclusion
public import CatLib.FusionCategory.Morita.BrauerPicardCoherence

/-! # Positive pairings and changes of factors

Any pair of module equivalences induces an arrow on the targets of two
compatible pairings. We detect its positive linearity on the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
  {M N L M' N' L' : PicardModule k C}

local notation "F" => toBrauerPicard k C
local notation "𝒫" => Center.ofBraided C
local notation "℘" => positiveNormalization k C
attribute [local instance] rightDual

/-- Pairings for the positively induced bimodules, before imposing compatibility. -/
abbrev PositivePairing (M N L : PicardModule k C) :=
  BrauerPicard.Pairing M.positiveBimodule N.positiveBimodule L.positiveBimodule

/-- The induced map on the center expressed with the Picard translations. -/
def PositivePairing.comparison (T : PositivePairing M N L) :
    M.centralTransport ⋙ N.centralTransport ≅ L.centralTransport :=
  (T.transportMap M.translation N.translation L.translation (hasInverse.{u,u+1} L)).val

theorem PositivePairing.realizes (T : PositivePairing M N L) :
    T.Realizes M.translation N.translation L.translation (PositivePairing.comparison T) :=
  T.transportMap_spec M.translation N.translation L.translation (hasInverse.{u,u+1} L)

theorem isModuleProduct_iff (T : PositivePairing M N L) :
    IsModuleProduct.{u,u+1} T ↔ ∀ X,
      (PositivePairing.comparison T).hom.app ((𝒫).obj X) ≫ (L.positiveIso X).hom =
        N.centralTransport.map (M.positiveIso X).hom ≫ (N.positiveIso X).hom :=
  isModuleProduct_iff_of_realizes.{u,u+1} (℘)
    (exists_normalizedPositiveSection.{u,u+1} k C).choose_spec (PositivePairing.realizes T)

variable {T : PositivePairing M N L} {U : PositivePairing M' N' L'}

open BrauerPicard (ofProduct)

/-- To lift a quotient of two bimodule arrows it suffices to check the
positive section for a representative completing the triangle. -/
theorem lift_triangle {X : BrauerPicard k C}
    (a : X ⟶ L.positiveBimodule) (b : X ⟶ L'.positiveBimodule)
    (h : ∀ J : BimoduleCategoryEquivalence C C L.fusionBimodule.carrier L'.fusionBimodule.carrier,
      a ≫ BrauerPicard.ofEquivalence (N := L'.positiveBimodule) J = b →
      ∀ Y, (L.translation.changeIso L'.translation J).hom.app ((𝒫).obj Y) ≫
        (L'.positiveIso Y).hom = (L.positiveIso Y).hom) :
    ∃ f : L ⟶ L', a ≫ (F).map f = b := by
  obtain ⟨J, hJ⟩ := BrauerPicard.ofEquivalence_surjective (inv a ≫ b)
  have e : a ≫ BrauerPicard.ofEquivalence (N := L'.positiveBimodule) J = b := by rw [hJ, IsIso.hom_inv_id_assoc]
  obtain ⟨f,hf⟩ := lift_of_positive J (h J e)
  exact ⟨f, by rw [hf]; exact e⟩

/-- The comparison of two positive pairings along arbitrary changes of factors
lifts to the module groupoid. -/
theorem IsModuleProduct.lift_change (hT : IsModuleProduct.{u,u+1} T)
    (hU : IsModuleProduct.{u,u+1} U) (f : M ⟶ M') (g : N ⟶ N') :
    ∃ a : L ⟶ L', ofProduct T ≫ (F).map a = ((F).map f ⊗ₘ (F).map g) ≫ ofProduct U := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  obtain ⟨d,rfl⟩ := ofEquivalence_surjective g
  let E := M.bimoduleEquivalence M' e
  let D := N.bimoduleEquivalence N' d
  apply lift_triangle
  intro J eq
  let := M.fusionBimodule.functor_linear M'.fusionBimodule E.functor
  let := N.fusionBimodule.functor_linear N'.fusionBimodule D.functor
  let := L.fusionBimodule.functor_linear L'.fusionBimodule J.functor
  let α := M.translation.changeIso M'.translation E
  let β := N.translation.changeIso N'.translation D
  let γ := L.translation.changeIso L'.translation J
  have w := ((PositivePairing.realizes T).change_iff (PositivePairing.realizes U)
    (hasInverse.{u,u+1} L') α β γ E D J (M.translation.changeIso_preservedBy M'.translation E)
    (N.translation.changeIso_preservedBy N'.translation D)
    (L.translation.changeIso_preservedBy L'.translation J)).mp
      ((BrauerPicard.isProductMap_iff T U E D J).mpr eq)
  intro X
  let Z := (𝒫).obj X
  have h := NatTrans.congr_app w Z
  change (PositivePairing.comparison T).hom.app Z ≫ γ.hom.app Z =
    N.centralTransport.map (α.hom.app Z) ≫ β.hom.app (M'.centralTransport.obj Z) ≫
      (PositivePairing.comparison U).hom.app Z at h
  apply (cancel_epi ((PositivePairing.comparison T).hom.app Z)).mp
  have a : α.hom.app Z ≫ (M'.positiveIso X).hom = (M.positiveIso X).hom := positiveIso_natural e X
  have c : β.hom.app Z ≫ (N'.positiveIso X).hom = (N.positiveIso X).hom := positiveIso_natural d X
  rw [← Category.assoc, h, (isModuleProduct_iff T).mp hT X, Category.assoc, Category.assoc,
    (isModuleProduct_iff U).mp hU X, ← β.hom.naturality_assoc, c, ← Functor.map_comp_assoc, a]

end CatLib.PicardModule
