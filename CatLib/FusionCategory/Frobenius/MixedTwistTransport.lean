/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:01:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedTwistActions
public import CatLib.FusionCategory.Frobenius.DiskMap

/-! # Transport of mixed multiplicity spaces by braided functors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open DiskMap
variable {E : Type*} [Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
  {F : C ⥤ E} [F.Braided] {A' B' D' S' : E}
  (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (d : D' ≅ F.obj D)

theorem square_turn : Square (combine a b) (combine a b) (turn A B).hom (turn A' B').hom :=
  (swap a b).comp (swap b a)

theorem square_letters (g : FreeGroup (Fin 2)) :
    Square (combine (combine a b) d) (combine (combine a b) d)
      (letters A B D g).asHom (letters A' B' D' g).asHom := by
  unfold Square
  symm
  refine free_intertwines (letters A' B' D') ((F.mapEnd _).comp (letters A B D))
    (combine (combine a b) d).hom ?_ ?_ g
  · change (letters A' B' D' _).asHom ≫ _ = _ ≫ F.map (letters A B D _).asHom
    rw [letter_zero,letter_zero,← tensorHom_id,← tensorHom_id]
    exact Eq.symm ((square_turn a b).tensor (identity d))
  change (letters A' B' D' _).asHom ≫ _ = _ ≫ F.map (letters A B D _).asHom
  rw [letter_one,letter_one,← id_tensorHom,← id_tensorHom]
  have h := DiskMap.associate a b d
  have k := h.symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)
  exact Eq.symm (h.comp (((identity a).tensor (square_turn b d)).comp k))

variable [F.Additive] [F.Linear ℂ] [F.Full] {S : C}

include a b d in
theorem transport (e : S' ≅ F.obj S) (ss : (mixed A B D S).IsSemisimpleRepresentation) :
    (mixed A' B' D' S').IsSemisimpleRepresentation := by
  let H := combine (combine a b) d
  let L : (S ⟶ ((A ⊗ B) ⊗ D)) →ₗ[ℂ] (S' ⟶ ((A' ⊗ B') ⊗ D')) :=
    (Linear.leftComp ℂ _ e.hom).comp ((Linear.rightComp ℂ _ H.inv).comp (F.mapLinearMap ℂ))
  refine Disk.Slots.by_images (fun _ : Unit => S ⟶ ((A ⊗ B) ⊗ D)) _
    (fun _ => mixed A B D S) (fun _ => L) ?_ ?_ (fun _ => ss)
  · intro _ g v
    have k : H.hom ≫ F.map (letters A B D g).asHom = (letters A' B' D' g).asHom ≫ H.hom :=
      square_letters a b d g
    change e.hom ≫ F.map (v ≫ (letters A B D g).asHom) ≫ H.inv =
      (e.hom ≫ F.map v ≫ H.inv) ≫ (letters A' B' D' g).asHom
    apply (cancel_mono H.hom).mp
    rw [F.map_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      H.inv_hom_id,Category.comp_id,← k]
    simp
  intro v
  obtain ⟨x,hx⟩ := F.map_surjective (e.inv ≫ v ≫ H.hom)
  refine ⟨fun _ => x,?_⟩
  rw [Fintype.sum_unique]
  change e.hom ≫ F.map x ≫ H.inv = v
  simp [hx]

end Cable


end CatLib.Frobenius.Growth
