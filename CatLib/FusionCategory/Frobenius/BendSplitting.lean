/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:17:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureStep
public import CatLib.FusionCategory.Frobenius.BraidRetract
public import CatLib.FusionCategory.Frobenius.Multidegree

/-! # From simple colored blocks to repeated objects in one fixed degree

Adding a stationary strand bends the source into the word. Decompose
the resulting ambient object into simples, keeping separate copies of
the same simple. The biproduct map identifying those copies is an
isomorphism on each individual word and intertwines every pure braid.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Sphere DualBlock
open BraidPadding (powerMap move_powerMap addStrand)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {M : Type 1} [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    {J : Type} [Fintype J] (s : J → SimpleClass M) {n : ℕ}

local notation "F" => SimpleClass.rep (C := M)
local notation "D" => (F ∘ s)

private def collapse : (⨁ D) ⟶ ⨁ F :=
  biproduct.desc (fun i => biproduct.ι F (s i))

private def identify : {k : ℕ} → (w : Fin k → J) → word D w ≅ word F (s ∘ w)
  | 0,_ => Iso.refl _
  | _+1,w => identify (w ∘ Fin.succ) ⊗ᵢ Iso.refl _

private theorem identify_incl {k : ℕ} (w : Fin k → J) :
    (identify s w).hom ≫ incl F (s ∘ w) = incl D w ≫ powerMap (collapse s) k := by
  induction k with
  | zero => simp [identify,incl,powerMap]
  | succ k ih =>
    change ((identify s (w ∘ Fin.succ)).hom ⊗ₘ 𝟙 _) ≫
      (incl F (s ∘ (w ∘ Fin.succ)) ⊗ₘ biproduct.ι F (s (w 0))) =
      (incl D (w ∘ Fin.succ) ⊗ₘ biproduct.ι D (w 0)) ≫
        (powerMap (collapse s) k ⊗ₘ collapse s)
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,ih,Category.id_comp]
    simp only [collapse,biproduct.ι_desc]

private theorem identify_move (w : Fin (n+1) → J) (g : (endpointPerm n).ker) :
    coloredMove D w (pureStep w g) ≫ (identify s w).hom =
      (identify s w).hom ≫ coloredMove F (s ∘ w) (pureStep (s ∘ w) g) := by
  have mono : Mono (incl F (s ∘ w)) := mono_of_mono_fac (incl_proj F (s ∘ w))
  apply (cancel_mono (incl F (s ∘ w))).mp
  rw [Category.assoc,identify_incl,← Category.assoc,coloredMove_incl,
    Category.assoc,Category.assoc,coloredMove_incl,← Category.assoc (identify s w).hom,identify_incl,Category.assoc]
  exact congrArg (incl D w ≫ ·) (move_powerMap (collapse s) (addStrand n g.val))

variable (h : ∀ w : Fin (n+1) → SimpleClass M,
  Representation.IsSemisimpleRepresentation ((firstAction (SimpleClass.rep (C := M)) w).comp (pureStep w)))

include h in
theorem repeat_colors (w : Fin (n+1) → J) :
    Representation.IsSemisimpleRepresentation ((firstAction D w).comp (pureStep w)) := by
  let e := Linear.homCongr ℂ (Iso.refl (𝟙_ M)) (identify s w)
  refine by_embedding _ _ e.toLinearMap e.injective ?_ (h (s ∘ w))
  intro g x
  change (𝟙 _ ≫ (x ≫ coloredMove D w (pureStep w g))) ≫ (identify s w).hom =
    ((𝟙 _ ≫ x) ≫ (identify s w).hom) ≫ coloredMove F _ (pureStep _ g)
  rw [Category.id_comp,Category.id_comp,Category.assoc,Category.assoc,identify_move]

include h in
theorem sum_colors :
    Representation.IsSemisimpleRepresentation
      ((multiplicities (⨁ D) (𝟙_ M) (n+1)).comp ((addStrand n).comp (endpointPerm n).ker.subtype)) := by
  refine by_images (fun w : Fin (n+1) → J => 𝟙_ M ⟶ word D w) _
    (fun w => (firstAction D w).comp (pureStep w)) (fun w => ColoredBraid.inclusion w ℂ D (𝟙_ M))
    (fun w g x => intertwine w ℂ D (𝟙_ M) (pureStep w g) x) ?_ (repeat_colors s h)
  intro v
  refine ⟨fun w => v ≫ proj D w,?_⟩
  change ∑ w : Fin (n+1) → J, (v ≫ proj D w) ≫ incl D w = v
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum]
  change v ≫ (∑ w : Fin (n+1) → J, selector D w) = v
  rw [sum_selector,Category.comp_id]

include h in
theorem pure_of_step (X S : M) :
    Representation.IsSemisimpleRepresentation
      ((multiplicities X S n).comp (endpointPerm n).ker.subtype) := by
  obtain ⟨m,t,⟨e⟩⟩ := exists_rep_decomposition ℂ (X ⊞ (Sᘁ : M))
  let a : Retract X (X ⊞ (Sᘁ : M)) := ⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
  let b : Retract (Sᘁ : M) (X ⊞ (Sᘁ : M)) := ⟨biprod.inr,biprod.snd,biprod.inr_snd⟩
  let u := a.trans (Retract.ofIso e)
  let v := b.trans (Retract.ofIso e)
  refine by_embedding _ _ (BraidPadding.step ℂ u v n) (BraidPadding.step_injective ℂ u v n)
    ?_ (sum_colors t h)
  exact fun g => BraidPadding.step_intertwine ℂ u v g.val

end CatLib.Frobenius.Disk.Slots
