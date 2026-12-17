/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:02:19 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Pairing
public import CatLib.Modular.WZW.AdjointBalancing
public import CatLib.Modular.WZW.AdjointPhase

/-! # Balancing with the folded highest summand -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)
variable (h : E₈.LongestAction k)

theorem dim_iso {X Y : C} (e : X ≅ Y) : E₈.probeValue k X 0 = E₈.probeValue k Y 0 := by
  have eq := typeOneTraceScalar_cyclic e.hom e.inv
  rw [e.hom_inv_id,e.inv_hom_id] at eq
  rw [probeValue_zero,probeValue_zero]
  exact eq

private theorem regular_trace (i : Fin r.n) (e : r.obj i ≅ (r.label i).closedModule (K))
    (hg : h.cactus.good (r.obj i)) :
    typeOneTraceScalar (r.obj i) (h.balancing.θ.hom.app ⟨r.obj i,hg⟩).hom =
    E₈.probeValue k (r.obj i) 0 * closedTwist k (r.label i) := by
  have ht := h.tr_closed_summand (K) (X := ⟨r.obj i,hg⟩) (r.label i) e.hom e.inv e.inv_hom_id
  erw [e.hom_inv_id,Category.id_comp,← dim_iso e] at ht
  exact ht

private theorem outer_trace (i : Fin r.n) (hi : r.Outer i) (hg : h.cactus.good (r.obj i)) :
    typeOneTraceScalar (r.obj i) (h.balancing.θ.hom.app ⟨r.obj i,hg⟩).hom =
    E₈.probeValue k (r.obj i) 0 * a.twist := by
  let X : h.Modules := ⟨r.obj i,hg⟩
  let p : h.line a ⊗ h.line (V) ⟶ X := h.cactus.good.homMk (r.retract i).r
  have he := h.balancing_projected_top a (V) p
  rw [a.adjointPhase (V) hi.1 rfl] at he
  let g : r.obj i ⟶ r.obj i := (h.balancing.θ.hom.app X).hom
  let f : r.obj i ⟶ r.obj i := g - a.twist • 𝟙 (r.obj i)
  refine typeOneTraceScalar_noniso (r.ind i) (f := g) ?_
  change ¬ IsIso f
  intro iso
  let F := TypeOne.forget (E₈.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (E₈.restricted k)
  have inj : Function.Injective (F.map f).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi.2
  apply inj
  rw [map_zero]
  exact sub_eq_zero.mpr he

theorem trace_term (i : Fin r.n) :
    typeOneTraceScalar (a.integrableModule ⊗ (V).integrableModule)
      (((r.retract i).r ≫ (r.retract i).i) ≫
        (h.balancing.θ.hom.app (h.line a ⊗ h.line (V))).hom) =
    E₈.probeValue k (r.obj i) 0 * closedTwist k (r.label i) := by
  let X := h.line a ⊗ h.line (V)
  have hg : h.cactus.good (r.obj i) := h.cactus.good.prop_of_mono (r.retract i).i X.property
  let Y : h.Modules := ⟨r.obj i,hg⟩
  let j : Y ⟶ X := h.cactus.good.homMk (r.retract i).i
  have eq : j ≫ h.balancing.θ.hom.app X = h.balancing.θ.hom.app Y ≫ j :=
    h.balancing.θ.hom.naturality j
  have w : (r.retract i).i ≫ (h.balancing.θ.hom.app X).hom =
      (h.balancing.θ.hom.app Y).hom ≫ (r.retract i).i :=
    congrArg (fun f : Y ⟶ X => f.hom) eq
  erw [Category.assoc,w,typeOneTraceScalar_cyclic,Category.assoc,(r.retract i).retract,
    Category.comp_id]
  change typeOneTraceScalar (r.obj i) (h.balancing.θ.hom.app Y).hom = _
  rcases r.piece i with ho|⟨ha,he,hi⟩
  · exact r.regular_trace h i ho.some hg
  rw [he,closedTwist_closedLabel]
  exact r.outer_trace h i ⟨ha,hi⟩ hg

theorem balancing :
    ∑ i, E₈.probeValue k (r.obj i) 0 * closedTwist k (r.label i) =
      E₈.probeValue k a.integrableModule 0 * E₈.probeValue k (V).integrableModule a.val *
        a.twist * (V).twist := by
  let h := E₈.longestAction k
  have eq : ∑ i, (r.retract i).r ≫ (r.retract i).i =
      𝟙 (a.integrableModule ⊗ (V).integrableModule) := by
    simp only [retract,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π r.obj _) (biproduct.ι r.obj _) r.iso.inv]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,r.iso.hom_inv_id]
  simp_rw [← r.trace_term h]
  rw [← map_sum,← Preadditive.sum_comp,eq,Category.id_comp,h.typeOneTraceScalar_tensor]

end Row

end CatLib.WZW.TypeE8
