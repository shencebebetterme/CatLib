/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.RecognitionEdges

/-! # Preservation of Hecke interchanges

The two routes around a square agree on every two-step path because
both presentations use the same coefficients. Semisimplicity extends
the square from those paths to arbitrary middle objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Recognition
open CategoryTheory MonoidalCategory MonoidalPreadditive Actions GeneratorInterchange Rows
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u
variable {C D : Type u} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    (H : HeckeRules C) (K : HeckeRules D)
    (P : Presentation H.e H.unit) (Q : Presentation K.e K.unit)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (e : ∀ i, atLabel K.e i ≅ F.obj (atLabel H.e i))

private theorem front (H : HeckeRules C) (P : Presentation H.e H.unit) (c d : Color)
    (x x' y' : Label) (hx : rgt d x x') (hy : y' ∈ fwd (some c) x') :
    (P.E c).inc x' y' .tip ≫ (H.gen c).rep ◁ P.R.into d x x' ≫
      (α_ (H.gen c).rep (atLabel H.e x) (H.gen d).rep).inv =
    pool (slide false d (.leaf (some c)) x x' y' .tip) (fun u =>
      val u.w • (P.R.into d u.y y' ≫ (P.E c).inc x u.y u.p ▷ (H.gen d).rep)) :=
  (P.E c).front d x x' y' .tip hx (by simpa [ok] using hy)


local notation "lc" => l H K P Q F e
local notation "rd" => r H K P Q F e
local notation "V" => atLabel H.e
local notation "W" => atLabel K.e

private theorem paths (c d : Color) (x x' y' : Label)
    (hx : rgt d x x') (hy : y' ∈ fwd (some c) x') :
    (Q.E c).inc x' y' .tip ≫ (K.gen c).rep ◁ Q.R.into d x x' ≫
      (α_ (K.gen c).rep (W x) (K.gen d).rep).inv ≫
      ((K.gen c).rep ◁ (e x).hom) ▷ (K.gen d).rep ≫
      ((lc c).app (V x)).hom ▷ (K.gen d).rep ≫
      ((rd d).app ((H.gen c).rep ⊗ V x)).hom =
    (e y').hom ≫ F.map ((P.E c).inc x' y' .tip ≫ (H.gen c).rep ◁ P.R.into d x x' ≫
      (α_ (H.gen c).rep (V x) (H.gen d).rep).inv) := by
  rw [← Category.assoc ((K.gen c).rep ◁ Q.R.into _ _ _),← Category.assoc,
    front K Q _ _ _ _ _ hx hy,front H P _ _ _ _ _ hx hy,pool_comp]
  rw [pool_map (fun f => F.map f) (by simp) (fun _ _ => by simp),comp_pool]
  apply pool_eq
  intro u hu
  obtain ⟨p,q⟩ := slide_ok _ _ _ _ _ _ _ u hu
  obtain ⟨y,t,w⟩ := u
  cases t with
  | node => contradiction
  | tip =>
    have hy' : y ∈ fwd (some c) x := by simpa [ok] using p
    change rgt d y y' at q
    simp only [Functor.map_smul,Linear.smul_comp,Linear.comp_smul,Functor.map_comp,
      Category.assoc]
    erw [← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,Category.assoc,
      l_enter H K P Q F e c x y hy',comp_whiskerRight,Category.assoc,(rd d).nat,
      r_enter_assoc H K P Q F e d y y' q]

private theorem square_simple (c d : Color) (x : Label) : Square (lc c) (rd d) (V x) := by
  unfold Square
  apply (cancel_mono (F.map (α_ (H.gen c).rep (V x) (H.gen d).rep).inv)).mp
  apply (cancel_epi ((α_ (K.gen c).rep (W x) (K.gen d).rep).inv ≫
      ((K.gen c).rep ◁ (e x).hom) ▷ (K.gen d).rep)).mp
  simp only [Category.assoc,← F.map_comp,Iso.hom_inv_id]
  rw [F.map_id,Category.comp_id]
  rw [associator_naturality_middle_assoc,Iso.inv_hom_id_assoc]
  apply (right K Q d x).map_ext (tensorLeft (K.gen c).rep)
  intro x' hx
  apply (left K Q c x').ext
  intro y' hy
  change (Q.E c).inc x' y' .tip ≫ (K.gen c).rep ◁ Q.R.into d x x' ≫ _ =
    (Q.E c).inc x' y' .tip ≫ (K.gen c).rep ◁ Q.R.into d x x' ≫ _
  erw [paths H K P Q F e c d x x' y' hx hy]
  erw [← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,Category.assoc,
    r_enter H K P Q F e d x x' hx,whiskerLeft_comp,Category.assoc,(lc c).nat_assoc,
    l_enter_assoc H K P Q F e c x' y' hy,F.map_comp,F.map_comp]

theorem crosses (c d : Color) : Cross (lc c) (rd d) := by
  intro Y
  unfold Square
  let A := F ⋙ tensorLeft (K.gen c).rep ⋙ tensorRight (K.gen d).rep
  apply Semisimple.map_ext_simple A (IsMultifusionCategory.semisimple (k := ℂ) Y)
  intro i g
  obtain ⟨x,rfl⟩ := H.e.surjective i
  apply (cancel_epi (A.map (atIso H.e H.unit x).hom)).mp
  rw [← Category.assoc _ (A.map g),← Category.assoc _ (A.map g),← A.map_comp]
  generalize (atIso H.e H.unit x).hom ≫ g = f
  change ((K.gen c).rep ◁ F.map f) ▷ (K.gen d).rep ≫ _ =
    ((K.gen c).rep ◁ F.map f) ▷ (K.gen d).rep ≫ _
  rw [← comp_whiskerRight_assoc,(lc c).nat,comp_whiskerRight,Category.assoc,
    (rd d).nat_assoc,← F.map_comp,associator_naturality_middle,F.map_comp,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,(rd d).nat,whiskerLeft_comp,
    Category.assoc,(lc c).nat]
  have sq := square_simple H K P Q F e c d x
  unfold Square at sq
  rw [← Category.assoc ((rd d).app _).hom,← Category.assoc,sq]
  simp only [Category.assoc]

end CatLib.MoritaClassification.RankTen.Path.Recognition
