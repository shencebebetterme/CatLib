/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:18:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NaturalRecoupling
public import CatLib.FusionCategory.Frobenius.MixedTwistTransport

/-! # Transporting the change of associator by a braided equivalence -/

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
attribute [local instance] finite_end

variable {E : Type*} [Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
  {F : C ⥤ E} [F.Braided] {A' B' D' X' Y' : E}
  (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (d : D' ≅ F.obj D)

variable (s : System C κ) (t : System E κ) (f : FreePair) [F.Additive] [F.Linear ℂ]

theorem square_profinite :
    Square (combine (combine a b) d) (combine (combine a b) d)
      (s.op A B D f).asHom (t.op A' B' D' f).asHom := by
  let k := (combine (combine a b) d).hom
  have u := (((s.cont A B D).map End.linearEquiv.toLinearMap).map
    (F.mapLinearMap ℂ)).map (Linear.leftComp ℂ _ k)
  have v := ((t.cont A' B' D').map End.linearEquiv.toLinearMap).map (Linear.rightComp ℂ _ k)
  refine u.dense_ext v (incl_dense _) ?_ f
  intro g
  change k ≫ F.map (s.op _ _ _ _).asHom = (t.op _ _ _ _).asHom ≫ k
  rw [s.discrete,t.discrete]
  exact square_letters a b d g

theorem square_assoc :
    Square (combine (combine a b) d) (combine a (combine b d))
      (s.assoc f A B D).hom (t.assoc f A' B' D').hom :=
  (square_profinite a b d s t f).comp (DiskMap.associate a b d)

variable [F.Full] {s f} (g : Adjustment s f)

def pushed : (A' ⊗ B') ≅ (A' ⊗ B') :=
  combine a b ≪≫ F.mapIso (g.e A B) ≪≫ (combine a b).symm

omit [F.Additive] [F.Linear ℂ] [F.Full] in
theorem square_pushed : Square (combine a b) (combine a b) (g.e A B).hom (pushed a b g).hom := by
  simp [Square,pushed]

omit [F.Additive] [F.Linear ℂ] in
theorem pushed_natural (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y)
    (h : A' ⟶ X') (k : B' ⟶ Y') :
    (pushed a b g).hom ≫ (h ⊗ₘ k) = (h ⊗ₘ k) ≫ (pushed x y g).hom := by
  obtain ⟨u,hu⟩ := F.map_surjective (a.inv ≫ h ≫ x.hom)
  obtain ⟨v,hv⟩ := F.map_surjective (b.inv ≫ k ≫ y.hom)
  have z := Square.tensor (show Square a x u h by simp [Square,hu])
    (show Square b y v k by simp [Square,hv])
  have j := (square_pushed a b g).comp z
  have l := z.comp (square_pushed x y g)
  unfold Square at j l
  rw [g.natural] at j
  exact (cancel_mono (combine x y).hom).mp (j.symm.trans l)

variable (F) [F.EssSurj]

def pushIso (A B : E) := pushed (F.objObjPreimageIso A).symm (F.objObjPreimageIso B).symm g

variable {F} in
omit [F.Additive] [F.Linear ℂ] in
theorem square_pushIso : Square (combine a b) (combine a b) (g.e A B).hom (pushIso F g A' B').hom := by
  have h : (pushed a b g).hom ≫ (𝟙 A' ⊗ₘ 𝟙 B') =
      (𝟙 A' ⊗ₘ 𝟙 B') ≫ (pushIso F g A' B').hom := pushed_natural a b g _ _ _ _
  rw [id_tensorHom_id,Category.comp_id,Category.id_comp] at h
  rw [← h]
  exact square_pushed a b g

def Adjustment.transfer : Adjustment t f where
  e := pushIso F g
  natural := fun _ _ => pushed_natural _ _ g _ _ _ _
  law U V W := by
    let a := (F.objObjPreimageIso U).symm
    let b := (F.objObjPreimageIso V).symm
    let d := (F.objObjPreimageIso W).symm
    have l := (square_pushIso (combine a b) d g).comp
      (((square_pushIso a b g).tensor (identity d)).comp (square_assoc a b d s t f))
    have m := (DiskMap.associate a b d).comp ((square_pushIso a (combine b d) g).comp
      ((identity a).tensor (square_pushIso b d g)))
    unfold Square at l m
    rw [g.law] at l
    exact (cancel_mono (combine a (combine b d)).hom).mp (l.symm.trans m)
end Cable


end CatLib.Frobenius.Growth
