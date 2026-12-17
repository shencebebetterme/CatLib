/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:22:28 +08:00
-/
module

public import CatLib.Modular.WZW.LongestCrossing
public import CatLib.Modular.WZW.TensorCyclic

/-! # The first hexagon on a cyclic highest module

The identity is between intertwiners, hence can be checked on the
highest vector tensored with any vector. On the other two homogeneous
inputs it is precisely multiplicativity of the Cartan phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (X Y Z : t.TypeOneModules k)

private theorem ext_three {x : X.obj.obj.V}
    (hx : ∀ v, ∃ r, X.obj.obj.ρ r x = v) {W : t.TypeOneModules k}
    (f g : X ⊗ (Y ⊗ Z) ⟶ W)
    (he : ∀ (i : Y.obj.Index) (j : Z.obj.Index),
      f.hom.val.hom.hom (x ⊗ₜ[ℂ] (Y.obj.p.basis i ⊗ₜ[ℂ] Z.obj.p.basis j)) =
      g.hom.val.hom.hom (x ⊗ₜ[ℂ] (Y.obj.p.basis i ⊗ₜ[ℂ] Z.obj.p.basis j))) :
    f = g := by
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.tensor_hom_ext_left (X := X.obj) (Y := (Y ⊗ Z).obj) f.hom g.hom hx
  intro v
  let m := TensorProduct.mk ℂ X.obj.obj.V (Y ⊗ Z).obj.obj.V x
  suffices e : f.hom.val.hom.hom.comp m = g.hom.val.hom.hom.comp m from LinearMap.congr_fun e v
  apply (Y.obj.p.basis.tensorProduct Z.obj.p.basis).ext
  rintro ⟨i,j⟩
  rw [Module.Basis.tensorProduct_apply]
  exact he i j

theorem hexagon (a : Weight t k) {x : X.obj.obj.V} (ha : GradedHighest a.val X.obj x)
    (hx : ∀ v, ∃ r, X.obj.obj.ρ r x = v) :
    (α_ X Y Z).hom ≫ (h.crossing X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (h.crossing X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (h.crossing X Z).hom := by
  apply (cancel_epi (α_ X Y Z).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply ext_three X Y Z hx
  intro i j
  let y := Y.obj.p.basis i
  let z := Z.obj.p.basis j
  have hy : Y.obj.p.proj (Y.obj.p.degree i) y = y := by simp [y]
  have hz : Z.obj.p.proj (Z.obj.p.degree j) z = z := by simp [z]
  have hyz : (Y ⊗ Z).obj.p.proj (Y.obj.p.degree i + Z.obj.p.degree j) (y ⊗ₜ[ℂ] z) = y ⊗ₜ[ℂ] z :=
    Y.obj.proj_tmul Z.obj hy hz
  change TensorProduct.assoc ℂ Y.obj.obj.V Z.obj.obj.V X.obj.obj.V
      ((h.crossing X (Y ⊗ Z)).hom.hom.val.hom.hom (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
    (h.crossing X Z).hom.hom.val.hom.hom.lTensor Y.obj.obj.V
      (TensorProduct.assoc ℂ Y.obj.obj.V X.obj.obj.V Z.obj.obj.V
        ((h.crossing X Y).hom.hom.val.hom.hom (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
  erw [h.highest X (Y ⊗ Z) a ha hyz, h.highest X Y a ha hy, map_smul,
    TensorProduct.assoc_tmul, ← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul,
    map_smul, LinearMap.lTensor_tmul, h.highest X Z a ha hz, TensorProduct.tmul_smul,
    smul_smul, cartanPhase_add_right]

end CatLib.WZW.DynkinType.LongestAction
