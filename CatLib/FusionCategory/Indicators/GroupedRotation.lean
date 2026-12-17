/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator

/-! # Cyclic rotation of equal blocks

Regrouping a tensor word into equal blocks conjugates one rotation of the
blocks to a power of one rotation of the letters.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] {V X : C} {k : ℕ}

/-- Replace each letter of a tensor word by a block of length `k`. -/
def tensorPowerBlocks (e : V ≅ tensorPowerObject X k) : (m : ℕ) →
    tensorPowerObject V m ≅ tensorPowerObject X (k*m)
  | 0 => Iso.refl _
  | m+1 => (e ⊗ᵢ tensorPowerBlocks e m) ≪≫ tensorPowerConcat X k (k*m)

/-- Regrouping is compatible with a cut between any two blocks. -/
theorem tensorPowerBlocks_cut (e : V ≅ tensorPowerObject X k) (a b n : ℕ) (h : b+a=n) :
    ((tensorPowerBlocks e a).hom ⊗ₘ (tensorPowerBlocks e b).hom) ≫
      (powerCut X (k*a) (k*b) (k*n) (by rw [← Nat.mul_add,h])).hom =
    (powerCut V a b n h).hom ≫ (tensorPowerBlocks e n).hom := by
  subst n
  simp only [powerCut,eqToIso_refl,Iso.trans_refl]
  induction a with
  | zero => simp [tensorPowerBlocks,tensorPowerConcat,tensorPowerObject]
  | succ a ih =>
    have eq := powerCut_assoc X k (k*a) (k*b) (k*(a+1)) (k*(b+a)) (k*(b+(a+1)))
      rfl (Nat.mul_add _ _ _).symm (Nat.mul_add _ _ _).symm rfl
    simp only [powerCut,eqToIso_refl,Iso.trans_refl] at eq
    change (((e.hom ⊗ₘ (tensorPowerBlocks e a).hom) ≫ (tensorPowerConcat X k (k*a)).hom) ⊗ₘ
        (tensorPowerBlocks e b).hom) ≫ _ =
      ((α_ _ _ _).hom ≫ V ◁ (tensorPowerConcat V a b).hom) ≫
        (e.hom ⊗ₘ (tensorPowerBlocks e (b+a)).hom) ≫ (tensorPowerConcat X k (k*(b+a))).hom
    rw [← tensorHom_comp_whiskerRight,Category.assoc,eq,
      associator_naturality_assoc,Category.assoc,tensorHom_comp_whiskerLeft_assoc,
      whiskerLeft_comp_tensorHom_assoc,ih]

theorem TensorWordRotation.block_groups {L : C} (R : TensorWordRotation L)
    (e : V ≅ tensorPowerObject X k) (a b n : ℕ) (h : a+b=n)
    (f : L ⟶ tensorPowerObject V n) :
    R.block X (k*a) (k*b) (k*n) (by rw [← Nat.mul_add,h]) (f ≫ (tensorPowerBlocks e n).hom) =
      R.block V a b n h f ≫ (tensorPowerBlocks e n).hom := by
  let u := (tensorPowerBlocks e a).hom
  let v := (tensorPowerBlocks e b).hom
  have hi : (tensorPowerBlocks e n).hom ≫
      (powerCut X (k*a) (k*b) (k*n) (by rw [← Nat.mul_add,Nat.add_comm,h])).inv =
      (powerCut V a b n (by omega)).inv ≫ (u ⊗ₘ v) := by
    apply (cancel_mono (powerCut X (k*a) (k*b) (k*n) (by rw [← Nat.mul_add,Nat.add_comm,h])).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,u,v]
    rw [tensorPowerBlocks_cut e a b n (by omega), Iso.inv_hom_id_assoc]
  have rot (g : L ⟶ tensorPowerObject V a ⊗ tensorPowerObject V b) :
      R.rotate _ _ (g ≫ (u ⊗ₘ v)) = R.rotate _ _ g ≫ (v ⊗ₘ u) := by
    rw [tensorHom_def,←Category.assoc,R.natural_rest,R.natural_first,Category.assoc,←tensorHom_def']
  simp only [TensorWordRotation.block]
  rw [Category.assoc,hi,←Category.assoc,rot,Category.assoc,tensorPowerBlocks_cut,Category.assoc]

private theorem iterate_groups {L : C} (R : TensorWordRotation L)
    (e : V ≅ tensorPowerObject X k) (m n : ℕ) (hk : 0 < k) (eq : k*(m+1) = n+1) :
    ∃ E : tensorPowerObject V (m+1) ≅ tensorPowerObject X (n+1), ∀ f : L ⟶ tensorPowerObject V (m+1),
      (R.block X 1 n (n+1) (by omega))^[k] (f ≫ E.hom) =
        R.block V 1 m (m+1) (by omega) f ≫ E.hom := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.mul_succ] at eq
    have e₁ : n = (k+1)*m + k := by omega
    subst n
    exact ⟨tensorPowerBlocks e (m+1),fun f =>
      ((R.iterate_eq_block X ((k+1)*m+k) k (by omega) _).trans (by
        simpa only [Nat.mul_one,Nat.add_sub_cancel] using! (R.block_groups e 1 m (m+1) (by omega) f)))⟩

section Linear

variable [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C]

/-- Taking a power of cyclic rotation gives the trace of a single rotation
on words grouped into blocks of that length. -/
theorem cyclicRotationLinear_trace_pow_groups (p : PivotalStructure C)
    (e : V ≅ tensorPowerObject X k) (m n : ℕ) (hk : 0 < k) (eq : k*(m+1) = n+1) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p X n ^ k) =
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p V m) := by
  let R : TensorWordRotation (𝟙_ C) :=
    ⟨rotateForm p,rotateForm_natural_first p,rotateForm_natural_rest p,rotateForm_tensor p⟩
  obtain ⟨E,hE⟩ := iterate_groups R e m n hk eq
  let A := cyclicRotationLinear ℂ p V m
  let B := cyclicRotationLinear ℂ p X n ^ k
  let L := Linear.homCongr ℂ (Iso.refl (𝟙_ C)) E
  have intertwine (f : 𝟙_ C ⟶ tensorPowerObject V (m+1)) : B (L f) = L (A f) := by
    change (cyclicRotationLinear ℂ p X n ^ k) ((𝟙 _ ≫ f) ≫ E.hom) =
      (𝟙 _ ≫ A f) ≫ E.hom
    rw [Category.id_comp,Category.id_comp,Module.End.pow_apply]
    exact hE f
  have h : L.conj A = B := by
    ext f
    obtain ⟨g,rfl⟩ := L.surjective f
    simpa [LinearEquiv.conj_apply] using (intertwine g).symm
  exact (congrArg (LinearMap.trace ℂ _) h.symm).trans (LinearMap.trace_conj' A L)

end Linear

end CatLib
