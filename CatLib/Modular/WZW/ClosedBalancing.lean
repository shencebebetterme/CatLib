/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:10:08 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedLineTwist
public import CatLib.TensorCategory.Pivotal.TraceIdeal

/-! # Balancing for a closed-alcove decomposition

Take the pivotal trace of the tensor-product twist. Its value on each
simple summand is the scalar twist times the vacuum probe. On the entire
product it is the Hopf pairing multiplied by the twists of both factors.
This is an identity for the actual modules, without character hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

def typeOneEvalUnit (t : DynkinType) (k : ℕ) :
    (𝟙_ (t.TypeOneModules k) ⟶ 𝟙_ (t.TypeOneModules k)) →ₗ[ℂ] ℂ where
  toFun f := f.hom.val.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev typeOneTraceScalar (X : t.TypeOneModules k) : (X ⟶ X) →ₗ[ℂ] ℂ :=
  (typeOneEvalUnit t k).comp (((t.typeOnePivotal k).cyclicTrace ℂ).tr X)

theorem typeOneTraceScalar_cyclic {X Y : t.TypeOneModules k} (f : X ⟶ Y) (g : Y ⟶ X) :
    typeOneTraceScalar X (f ≫ g) = typeOneTraceScalar Y (g ≫ f) :=
  congrArg (typeOneEvalUnit t k) (((t.typeOnePivotal k).cyclicTrace ℂ).cyclic f g)

namespace LongestAction
variable (h : t.LongestAction k)

theorem tr_closed_summand (hk : 1 ≤ k) {X : h.Modules} (a : Weight t (k+1))
    (p : X.obj ⟶ a.closedModule hk) (i : a.closedModule hk ⟶ X.obj)
    (hi : i ≫ p = 𝟙 _) :
    typeOneTraceScalar X.obj ((p ≫ i) ≫ (h.balancing.θ.hom.app X).hom) =
      t.probeValue k (a.closedModule hk) 0 * closedTwist k a := by
  have : Mono i := mono_of_mono_fac hi
  have ha := h.cactus.good.prop_of_mono i X.property
  let Y : h.Modules := ⟨a.closedModule hk,ha⟩
  let j : Y ⟶ X := h.cactus.good.homMk i
  have n : j ≫ h.balancing.θ.hom.app X = h.balancing.θ.hom.app Y ≫ j :=
    h.balancing.θ.hom.naturality j
  erw [h.closed_line_twist hk a ha, Linear.smul_comp, Category.id_comp] at n
  have w : i ≫ (h.balancing.θ.hom.app X).hom = closedTwist k a • i :=
    congrArg (fun f : Y ⟶ X => f.hom) n
  rw [Category.assoc, w, Linear.comp_smul, map_smul, typeOneTraceScalar_cyclic, hi,
    smul_eq_mul, mul_comm, probeValue_zero]
  rfl

private theorem tr_closed_split (hk : 1 ≤ k) {X : h.Modules} {m : ℕ}
    (f : Fin m → Weight t (k+1)) (e : X.obj ≅ ⨁ fun i => (f i).closedModule hk) :
    typeOneTraceScalar X.obj (h.balancing.θ.hom.app X).hom =
      ∑ i, t.probeValue k ((f i).closedModule hk) 0 * closedTwist k (f i) := by
  let V := fun i => (f i).closedModule hk
  have eq : ∑ j, (e.hom ≫ biproduct.π V j) ≫ (biproduct.ι V j ≫ e.inv) = 𝟙 X.obj := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  erw [← Category.id_comp (h.balancing.θ.hom.app X).hom, ← eq, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun j _ => h.tr_closed_summand hk (X := X) (f j) _ _ ?_
  rw [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self]

set_option maxRecDepth 3000 in
theorem typeOneTraceScalar_tensor (a b : Weight t k) :
    typeOneTraceScalar (a.integrableModule ⊗ b.integrableModule)
      (h.balancing.θ.hom.app (h.line a ⊗ h.line b)).hom =
      t.probeValue k a.integrableModule 0 * t.probeValue k b.integrableModule a.val *
        a.twist * b.twist := by
  have d : typeOneTraceScalar (a.integrableModule ⊗ b.integrableModule)
      (doubleBraiding (h.line a) (h.line b)).hom.hom =
      t.probeValue k a.integrableModule 0 * t.probeValue k b.integrableModule a.val := by
    change ((t.typeOnePivotal k).leftTrace
      (doubleBraiding (h.line a) (h.line b)).hom.hom).hom.val.hom.hom (1 : ℂ) = _
    rw [t.typeOneTrace]
    change ((t.weightPivotal k).leftTrace
      ((h.crossing a.integrableModule b.integrableModule).hom.hom ≫
        (h.crossing b.integrableModule a.integrableModule).hom.hom)).val.hom.hom (1 : ℂ) = _
    rw [t.probeValue_integrable]
    exact h.probe_trace (h.loop_integrable a b)
  rw [h.balancing.tensor, h.line_twist, h.line_twist, MonoidalCategory.tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul]
  change typeOneTraceScalar (a.integrableModule ⊗ b.integrableModule)
    ((b.twist * a.twist) • (doubleBraiding (h.line a) (h.line b)).hom.hom) = _
  rw [map_smul, smul_eq_mul, d]
  ring

end LongestAction

/-- Weighted balancing on the actual closed-alcove decomposition of a tensor
product of two interior simple modules. -/
theorem closed_balancing (hk : 1 ≤ k) (a b : Weight t k) {m : ℕ}
    (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk) :
    ∑ i, t.probeValue k ((f i).closedModule hk) 0 * closedTwist k (f i) =
      t.probeValue k a.integrableModule 0 * t.probeValue k b.integrableModule a.val *
        a.twist * b.twist := by
  let h := t.longestAction k
  exact (h.tr_closed_split hk (X := h.line a ⊗ h.line b) f e).symm.trans
    (h.typeOneTraceScalar_tensor a b)

end CatLib.WZW.DynkinType
