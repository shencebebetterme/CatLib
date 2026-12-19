/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:26:12 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.RotationTensor

/-! # Full turns in the pivotal cover -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
set_option backward.isDefEq.respectTransparency false

/-- The chosen double-dual component of a right-associated word. -/
def wordLift (V : PivotalPair C) : ∀ n, tensorPowerObject V.obj n ≅
    (doubleDual C).obj (tensorPowerObject V.obj n)
  | 0 => doubleDualUnit
  | n+1 => (V.lift ⊗ᵢ wordLift V n) ≪≫ doubleDualTensor _ _

def word (V : PivotalPair C) (n : ℕ) : PivotalPair C :=
  ⟨tensorPowerObject V.obj n, wordLift V n⟩

omit [RightRigidCategory C] in
private theorem append_cut (X : C) (a b m : ℕ) (h : b+a = m) :
    (powerCut X a b m h).hom ▷ X ≫ (append X m).hom =
      (α_ _ _ _).hom ≫ tensorPowerObject X a ◁ (append X b).hom ≫
        (powerCut X a (b+1) (m+1) (by omega)).hom := by
  have e := powerCut_assoc X a b 1 m (b+1) (m+1) h (by omega) (by omega) (by omega)
  rw [cut_back,cut_back] at e
  apply (cancel_epi ((tensorPowerObject X a ⊗ tensorPowerObject X b) ◁ (ρ_ X).hom)).mp
  erw [whisker_exchange_assoc, e, associator_naturality_right_assoc,whiskerLeft_comp,assoc]
  rfl

omit [RightRigidCategory C] in
private theorem cut_append (X : C) (a b m : ℕ) (h : b+a = m) :
    (append X b).hom ▷ tensorPowerObject X a ≫ (powerCut X (b+1) a (m+1) (by omega)).hom =
      (α_ _ _ _).hom ≫ (powerCut X b (a+1) (m+1) (by omega)).hom := by
  have e := powerCut_assoc X b 1 a (b+1) (a+1) (m+1) (by omega) rfl (by omega) (by omega)
  rw [cut_back,cut_front,comp_whiskerRight,assoc] at e
  apply (cancel_epi ((tensorPowerObject X b ◁ (ρ_ X).hom) ▷ tensorPowerObject X a)).mp
  rw [e, associator_naturality_middle_assoc]
  rfl

omit [RightRigidCategory C] in
private theorem cut_succ (X : C) (a b m : ℕ) (h : b+a = m) :
    (powerCut X (a+1) b (m+1) (by omega)).hom =
      (α_ X _ _).hom ≫ X ◁ (powerCut X a b m h).hom := by
  subst m
  simp only [powerCut,eqToIso_refl,Iso.trans_refl,tensorPowerConcat,
    Iso.trans_hom,whiskerLeftIso_hom]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

def block (V : PivotalPair C) (a b m : ℕ) (h : b+a = m)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj m) : 𝟙_ C ⟶ tensorPowerObject V.obj m :=
  rotate k (word V a) (tensorPowerObject V.obj b)
    (f ≫ (powerCut V.obj a b m h).inv) ≫ (powerCut V.obj b a m (by omega)).hom

theorem block_step (V : PivotalPair C) (a b m : ℕ) (h : b+a = m)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj (m+1)) :
    block k V a (b+1) (m+1) (by omega) (step k V m f) =
      block k V (a+1) b (m+1) (by omega) f := by
  let X := V.obj
  let Y := tensorPowerObject X a
  let Z := tensorPowerObject X b
  let p := powerCut X a b m h
  let F := f ≫ X ◁ p.inv
  have e : step k V m f ≫ (powerCut X a (b+1) (m+1) (by omega)).inv =
      (rotate k V (Y ⊗ Z) F ≫ (α_ Y Z X).hom) ≫ Y ◁ (append X b).hom := by
    apply (cancel_mono (powerCut X a (b+1) (m+1) (by omega)).hom).mp
    rw [assoc,Iso.inv_hom_id,comp_id,step_apply,assoc,assoc,← append_cut X a b m h,
      ← assoc,← rotate_natural]
    simp [F,p,X,← whiskerLeft_comp]
    exact (comp_id f).symm
  have e' : F ≫ (α_ X Y Z).inv = f ≫ (powerCut X (a+1) b (m+1) (by omega)).inv := by
    apply (cancel_mono (powerCut X (a+1) b (m+1) (by omega)).hom).mp
    erw [assoc f (powerCut X (a+1) b (m+1) _).inv,Iso.inv_hom_id,comp_id,assoc,cut_succ X a b m h,Iso.inv_hom_id_assoc]
    simp [F,p,X,← whiskerLeft_comp]
    exact comp_id f
  unfold block
  erw [e,rotate_natural k (word V a) _ (append X b).hom,assoc,cut_append X a b m h,← assoc,rotate_tensor k V (word V a),e']
  rfl


theorem step_block (V : PivotalPair C) (a b m : ℕ) (h : b+a = m+1)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj (m+1)) :
    ((step k V m).toLinearMap ^ a) f = block k V a b (m+1) h f := by
  induction a generalizing b f with
  | zero =>
    rw [Nat.add_zero] at h
    subst b
    let T := tensorPowerObject V.obj (m+1)
    have i : powerCut V.obj (m+1) 0 (m+1) (by omega) = ρ_ T :=
      Iso.ext (tensorPowerConcat_unit V.obj (m+1))
    have j : powerCut V.obj 0 (m+1) (m+1) rfl = λ_ T := Iso.ext (comp_id _)
    unfold block
    rw [i,j,pow_zero,Module.End.one_apply]
    have u := rotate_with k (Pairings.unit (C := C)) (f ≫ (λ_ T).inv)
    rw [show (Pairings.unit (C := C)).liftIso = doubleDualUnit by exact Iso.ext rfl] at u
    erw [u]
    change f = rotateFormWith (ρ_ (𝟙_ C)).inv (ρ_ (𝟙_ C)).hom (f ≫ (λ_ T).inv) ≫ _
    unfold rotateFormWith
    monoidal
  | succ a ih =>
    rw [pow_succ,Module.End.mul_apply,ih (b+1) (by omega)]
    exact block_step k V a b m (by omega) f

/-- One tour of a word is the double dual of the invariant, transported
back along the chosen lift on each letter. -/
theorem full_turn (V : PivotalPair C) (m : ℕ)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj (m+1)) :
    ((step k V m).toLinearMap ^ (m+1)) f =
      doubleDualUnit.hom ≫ (doubleDual C).map f ≫ (wordLift V (m+1)).inv := by
  rw [step_block k V (m+1) 0 m (by omega)]
  have i : powerCut V.obj (m+1) 0 (m+1) (by omega) = ρ_ (tensorPowerObject V.obj (m+1)) :=
    Iso.ext (tensorPowerConcat_unit V.obj (m+1))
  unfold block
  rw [i,show powerCut V.obj 0 (m+1) (m+1) rfl = λ_ (tensorPowerObject V.obj (m+1))
    from Iso.ext (comp_id _)]
  exact rotate_end k (word V (m+1)) f

end CatLib.FusionCenter.PivotalPair
