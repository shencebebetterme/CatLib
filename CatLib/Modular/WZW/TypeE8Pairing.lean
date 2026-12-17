/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:58:52 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Row
public import CatLib.Modular.WZW.IndecomposableTrace

/-! # The E₈ adjoint product tested against an arbitrary alcove simple -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)

theorem outer_factor (i : Fin r.n) (hi : r.Outer i) :
    IsSubquotientOf (a.adjointSum.secondModule (K) dualCoxeter_gt_two) (r.obj i) :=
  a.adjointSum.second_subquotient_of_highest (K) dualCoxeter_gt_two (r.outer_highest i hi)

theorem pairing (i : Fin r.n) (c : L) :
    E₈.probeValue k (r.obj i) 0 * E₈.probeValue k c.integrableModule (r.label i).val =
    E₈.probeValue k c.integrableModule 0 * E₈.probeValue k (r.obj i) c.val := by
  let h := E₈.longestAction k
  rcases r.piece i with ho|⟨ha,he,hi⟩
  · obtain ⟨e⟩ := ho
    let : Simple ((r.label i).closedModule (K)) := (r.label i).simple_closed (K)
    have hs : IsSubquotientOf ((r.label i).closedModule (K)) (r.obj i) :=
      ⟨r.obj i,𝟙 _,e.hom,inferInstance,inferInstance⟩
    exact h.pairing_indecomposable (r.ind i) hs c _ (h.loop_closed (K) (r.label i) _)
  let y : Weight E₈ (k+2) := ⟨a.val,a.property.trans (by omega)⟩
  obtain ⟨w,hw⟩ := (E₈.affineRelated_iff_secondLinked k adjoint_small y a.adjointSum).mpr
    (Or.inr (Or.inr ⟨ha,rfl⟩))
  rw [he,show (closedLabel a).val = y.val from rfl,probeValue_affine c.integrableModule hw]
  let : Simple (a.adjointSum.secondModule (K) dualCoxeter_gt_two) :=
    a.adjointSum.simple_second (K) dualCoxeter_gt_two
  exact h.pairing_indecomposable (r.ind i) (r.outer_factor i ⟨ha,hi⟩) c _
    (h.loop_second (K) dualCoxeter_gt_two a.adjointSum _)

theorem probe_product (c : L) :
    ∑ i, E₈.probeValue k (r.obj i) 0 * E₈.probeValue k c.integrableModule (r.label i).val =
      E₈.probeValue k a.integrableModule 0 * E₈.probeValue k c.integrableModule a.val *
        E₈.probeValue k (V).integrableModule c.val := by
  have h : E₈.probeValue k a.integrableModule 0 * E₈.probeValue k c.integrableModule a.val =
      E₈.probeValue k c.integrableModule 0 * E₈.probeValue k a.integrableModule c.val :=
    closed_pairing (K) (closedLabel a) c
  simp_rw [r.pairing _ c]
  rw [← Finset.mul_sum,← probeValue_decomposition c.val _ r.iso,probeValue_tensor,h,mul_assoc]

end Row

end CatLib.WZW.TypeE8
