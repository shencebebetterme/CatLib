/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:18:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StandardInput

/-! # Cyclic period choices on the standard disk attachments -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}



open Sphere Spelling
variable [Fintype I] [Fintype K] {w : Fin n → I} (r : ℕ)
local notation "Q" => modelColors F E τ
local notation "π" => projection r (stabilizer w)
local notation "c" => content w ∘ τ
variable (σ : Representation ℂ (Colored r w) (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (projection r (stabilizer w) g) v = v ≫ coloredMove F w g)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ modelColors F E τ) = 𝟙 _)
local notation "L" => standardDisks F E τ r σ action t ht


theorem Spelling.align_cycle (X : K → C)
    {a b d e : Index K} (u : Spelling a) (v : Spelling b) (z : Spelling d) (y : Spelling e) :
    Spelling.cycle X u v z y ≫ (align X y y u u v v z z).hom =
      (align X u u v v z z y y).hom ≫ turnHom X u.seq v.seq z.seq y.seq := by
  simp only [Spelling.cycle,turnHom,align,tensorIso_hom,Category.assoc,
    BraidedCategory.braiding_naturality_assoc,associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight,associator_inv_naturality,whiskerRight_comp_tensorHom]

theorem standard_paths : RotationPaths Q τ t σ L := by
  intro p
  let o := Classical.choice (active_order τ _ _ _ _ p.active)
  let o' := Classical.choice (active_order τ _ _ _ _ (p.turn τ).active)
  obtain ⟨g,hg,eq⟩ := rotate_disks F E τ r (letters p.first) (letters p.second)
    (letters p.third) (letters p.last) o o'
  refine ⟨π g,1,1,hg,?_⟩
  intro z
  rw [standard_input,standard_input,action]
  apply (coordinates F E τ (letters p.last) (letters p.first) (letters p.second)
    (letters p.third) o').injective
  erw [LinearEquiv.apply_symm_apply,eq,LinearEquiv.apply_symm_apply]
  rw [Category.assoc,Category.assoc]
  exact congrArg (z ≫ ·) (align_cycle Q _ _ _ _)

open groupCohomology

/-- Once the four-point restrictions are semisimple, a single family
of normalizations gives cyclicity on all the cocycles at once. -/
theorem standard_cyclic (hr : 0 < r) (ss : SliceSemisimple τ σ) :
    ∃ N : Normalizations τ σ, ∀ b' : cocycles₁ (Rep.of σ.dual),
    PositiveCyclic Q c t.toPivotal (samples Q τ t σ L hr N b') :=
  cyclic_choices Q τ t σ L hr ht ss (standard_paths F E τ r σ action t ht)

end CatLib.Frobenius.Disk
