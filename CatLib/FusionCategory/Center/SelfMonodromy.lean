/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:32:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.FusionCategory.Dimension.GaloisRibbon

/-! # Self-monodromy on a trivalent channel

The square of a central crossing acts on morphisms from the underlying
object to its tensor square. Scalar action on this channel is detected
by fully faithful tensor functors and is independent of the representative.
Neither ambient category needs a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [FusionCategory k C]
    [Category* D] [FusionCategory k D] {A : C} {B : D} {z w : k}

/-- A half-braiding exists whose square acts by `z` on the self-channel. -/
def HasCentralMonodromy (A : C) (z : k) : Prop :=
  ∃ b : HalfBraiding A, ∀ f : A ⟶ A ⊗ A,
    f ≫ (b.β A).hom ≫ (b.β A).hom = z • f

namespace HasCentralMonodromy

theorem unique (h : HasCentralMonodromy A z) (g : HasCentralMonodromy A w)
    [Subsingleton (HalfBraiding A)] (p : 0 < Module.finrank k (A ⟶ A ⊗ A)) : z = w := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨d,hd⟩ := g
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
  rw [Subsingleton.elim d b] at hd
  exact smul_left_injective k hf ((hb f).symm.trans (hd f))

theorem conjugate (h : HasCentralMonodromy A z) (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    HasCentralMonodromy A (σ z) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun f => (hb f).trans (conjugate_smul σ z f).symm⟩

theorem of_iso {X : C} (h : HasCentralMonodromy A z) (e : X ≅ A) :
    HasCentralMonodromy X z := by
  obtain ⟨b,hb⟩ := h
  let d := TensorIdentityAut.transportHalfBraiding b e.symm
  refine ⟨d,fun f => ?_⟩
  let u := e ⊗ᵢ e
  have a : (d.β X).hom ≫ u.hom = u.hom ≫ (b.β A).hom := by
    change (e.hom ▷ X ≫ (b.β X).hom ≫ X ◁ e.inv) ≫ (e.hom ⊗ₘ e.hom) =
      (e.hom ⊗ₘ e.hom) ≫ (b.β A).hom
    conv_lhs => rw [tensorHom_def']
    conv_rhs => rw [tensorHom_def]
    rw [Category.assoc,Category.assoc,← whiskerLeft_comp_assoc,e.inv_hom_id,
      whiskerLeft_id,Category.id_comp,Category.assoc,b.naturality]
  have t := hb (e.inv ≫ f ≫ u.hom)
  rw [Category.assoc,← Linear.comp_smul] at t
  apply (cancel_mono u.hom).mp
  rw [Category.assoc,Category.assoc,a,← Category.assoc (d.β X).hom,a,Linear.smul_comp]
  simpa only [Category.assoc] using (cancel_epi e.inv).mp t

theorem of_map (h : HasCentralMonodromy B z)
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Monoidal] [F.Linear k] (e : F.obj A ≅ B) :
    HasCentralMonodromy A z := by
  obtain ⟨b,hb⟩ := h.of_iso e
  let r := ((RelativeCenter.restrict F).obj ⟨F.obj A,b⟩).2
  let d := RelativeCenter.preimageHalfBraiding F (X := A) r
  have a : F.map (d.β A).hom ≫ δ F A A = δ F A A ≫ (b.β (F.obj A)).hom := by
    change F.map (F.preimageIso ((μIso F A A).symm ≪≫ b.β (F.obj A) ≪≫
      μIso F A A)).hom ≫ _ = _
    simp
  refine ⟨d,fun f => F.map_injective ?_⟩
  apply (cancel_mono (δ F A A)).mp
  rw [F.map_comp,F.map_comp,F.map_smul,Category.assoc,Category.assoc,a,
    ← Category.assoc (F.map (d.β A).hom),a,Linear.smul_comp]
  simpa only [Category.assoc] using hb (F.map f ≫ δ F A A)

end HasCentralMonodromy
end CatLib
