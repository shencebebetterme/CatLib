/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:54:47 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedBalancing
public import CatLib.Modular.WZW.AdjointSummands

/-! # Tracing central probes on an indecomposable summand -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

open LieTheory.Affine AlternatingFourier in
theorem probeValue_affine (Y : t.TypeOneModules k) {a b : Fin t.rank → ℕ} {w : t.WeylGroup}
    (h : t.affineRelated k w a b) : t.probeValue k Y a = t.probeValue k Y b := by
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  rw [t.probeValue_eq,t.probeValue_eq,← t.sum_onLattice k Y.obj Y.property w (t.probePhase k a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := t.dynkinCoordinates.symm (Y.obj.p.degree i)
  change B (q (t.shiftWeight a)) (w • q x) = B (q (t.shiftWeight b)) (q x)
  have e : q (t.shiftWeight a) = w • q (t.shiftWeight b) := (t.affineRelated_iff k w a b).mp h
  rw [e]
  exact inv _ _ _

theorem typeOneTraceScalar_noniso {X : t.TypeOneModules k} (d : Indecomposable X)
    {f : X ⟶ X} {z : ℂ} (hn : ¬ IsIso (f - z • 𝟙 X)) :
    typeOneTraceScalar X f = t.probeValue k X 0 * z := by
  have h := ((t.typeOnePivotal k).cyclicTrace ℂ).trace_noniso
    (LocallyFinite.finite_length ℂ X) d _ hn
  have hz : typeOneTraceScalar X (f - z • 𝟙 X) = 0 :=
    (congrArg (typeOneEvalUnit t k) h).trans (map_zero _)
  rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul,mul_comm] at hz
  rw [hz,probeValue_zero]
  rfl

theorem typeOneTraceScalar_central {X S : t.TypeOneModules k} [Simple S]
    (d : Indecomposable X) (hs : IsSubquotientOf S X)
    (f : 𝟭 (t.TypeOneModules k) ⟶ 𝟭 (t.TypeOneModules k)) (z : ℂ)
    (he : f.app S = z • 𝟙 S) :
    typeOneTraceScalar X (f.app X) = t.probeValue k X 0 * z := by
  let F : ∀ U : t.TypeOneModules k, U ⟶ U := fun U => f.app U
  let g : 𝟭 (t.TypeOneModules k) ⟶ 𝟭 (t.TypeOneModules k) := {
    app Y := F Y - z • 𝟙 Y
    naturality := by
      intro U V p
      change p ≫ (F V - z • 𝟙 V) = (F U - z • 𝟙 U) ≫ p
      rw [Preadditive.comp_sub,Preadditive.sub_comp,Linear.comp_smul,Linear.smul_comp,
        Category.comp_id,Category.id_comp]
      have e : p ≫ F V = F U ≫ p := f.naturality p
      rw [e] }
  have hn := (LocallyFinite.finite_length ℂ X).central_nonunit hs g
    (show F S - z • 𝟙 S = 0 from sub_eq_zero.mpr he)
  exact typeOneTraceScalar_noniso d fun hi => hn ((isUnit_iff_isIso _).mpr hi)

namespace LongestAction
variable (h : t.LongestAction k)

theorem trace_loop (X Y : t.TypeOneModules k) :
    typeOneTraceScalar X ((h.loop Y).app X) =
      ((t.weightPivotal k).leftTrace
        ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom)).val.hom.hom (1 : ℂ) := by
  change ((t.typeOnePivotal k).leftTrace ((h.loop Y).app X)).hom.val.hom.hom (1 : ℂ) = _
  rw [t.typeOneTrace]
  exact congrArg (fun g : End (𝟙_ (t.WeightModules k)) => (End.asHom g).val.hom.hom (1 : ℂ))
    (trace_partial_right (t.weightPivotal k)
      ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom)).symm

theorem pairing_indecomposable {X S : t.TypeOneModules k} [Simple S]
    (d : Indecomposable X) (hs : IsSubquotientOf S X)
    (c : Weight t k) (z : ℂ) (e : (h.loop c.integrableModule).app S = z • 𝟙 S) :
    t.probeValue k X 0 * z =
      t.probeValue k c.integrableModule 0 * t.probeValue k X c.val := by
  let : Simple c.integrableModule.obj := inferInstanceAs (Simple c.alcoveModule)
  have f := h.loop_top (X := c.integrableModule) X c.val c.alcoveVector_highest.proj c.alcoveVector_highest.ne_zero
    (c.basis_height_le c.coord_factorial_ne_zero c.alcoveVector_highest)
  rw [← typeOneTraceScalar_central d hs (h.loop c.integrableModule) z e,
    h.trace_loop,← h.probe_trace f]
  let p := t.weightPivotal k
  have et (U V : t.WeightModules k) (a : U ⟶ V) (b : V ⟶ U) :
      leftQuantumTrace ((a ≫ b) ≫ p.iso.hom.app U) =
      leftQuantumTrace ((b ≫ a) ≫ p.iso.hom.app V) := by
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc,
      ← p.iso.hom.naturality, Category.assoc]
    rfl
  exact congrArg (fun g : End (𝟙_ (t.WeightModules k)) => (End.asHom g).val.hom.hom (1 : ℂ))
    (et _ _ (h.crossing X c.integrableModule).hom.hom (h.crossing c.integrableModule X).hom.hom)

end LongestAction

end CatLib.WZW.DynkinType
