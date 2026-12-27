/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:22:34 +08:00
-/
module

public import CatLib.Modular.WZW.WeightPivotal
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Trace-sphericality of the rank-one quantum pivot

The right pivotal trace on a finite quantum-group module is the trace
with inverse pivot. In rank one the pivot is the single torus operator.
Its difference with its inverse is a scalar multiple of a commutator,
so it pairs to zero against every module endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)

theorem antipode_pivot :
    HopfAlgebra.antipode ℂ (t.pivot k).val = (t.pivot k).inv :=
  left_inv_eq_right_inv (t.pivot_groupLike k).antipode_mul_cancel (t.pivot k).val_inv

/-- The categorical right trace evaluates to the ordinary trace with inverse pivot. -/
theorem pivotalRightTrace {X : t.Representations k} (f : X ⟶ X) :
    ((t.pivotal k).rightTrace f).hom.hom (1 : ℂ) =
      LinearMap.trace ℂ X.V (X.ρ (t.pivot k).inv ∘ₗ f.hom.hom) := by
  rw [PivotalStructure.rightTrace_eq_leftTrace_mate, t.pivotalTrace]
  have h : (rightAdjointMate f).hom.hom = f.hom.hom.dualMap := by
    apply LinearMap.ext
    intro φ
    exact LinearMap.ext (FiniteModuleRep.rightAdjointMate_apply f φ)
  rw [h]
  change LinearMap.trace ℂ (Module.Dual ℂ X.V)
    (Module.Dual.transpose (f.hom.hom ∘ₗ X.ρ (HopfAlgebra.antipode ℂ (t.pivot k).val))) = _
  rw [t.antipode_pivot, LinearMap.trace_transpose', LinearMap.trace_comp_comm']

/-- A single root string gives identical torus and inverse-torus traces
against every intertwiner, in arbitrary rank. -/
theorem trace_torus_eq_inv {X : t.Representations k} (f : X ⟶ X) (i : Fin t.rank) :
    LinearMap.trace ℂ X.V (X.ρ (specialize (t.quantumDatum k) (Lusztig.torus (t.quantumDatum k) i))
      ∘ₗ f.hom.hom) =
    LinearMap.trace ℂ X.V (X.ρ (specialize (t.quantumDatum k) (torusInv (t.quantumDatum k) i))
      ∘ₗ f.hom.hom) := by
  let D := t.quantumDatum k
  let e := generator D (.E i)
  let g := generator D (.F i)
  have h : e*g - g*e = D.coeff i • (specialize D (Lusztig.torus D i) -
      specialize D (torusInv D i)) := (generator_relations D).comm i
  have hc : f.hom.hom * X.ρ e = X.ρ e * f.hom.hom := LinearMap.ext (f.comm e)
  have he : LinearMap.trace ℂ X.V (X.ρ (e*g - g*e) * f.hom.hom) = 0 := by
    rw [map_sub, map_mul X.ρ, map_mul X.ρ, sub_mul, map_sub, mul_assoc,
      LinearMap.trace_mul_comm ℂ (X.ρ e), mul_assoc, hc, mul_assoc, sub_self]
  rw [h, map_smul, smul_mul_assoc, map_smul, smul_eq_mul, map_sub, sub_mul, map_sub] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (D.coeff_ne_zero i))

theorem pivotWord_eq_singleton (ht : t.rank = 1) (i : Fin t.rank) : t.pivotWord = [i] := by
  let : Subsingleton (Fin t.rank) := by rw [ht]; infer_instance
  have h (w : List (Fin t.rank)) :
      wordPairing (t.quantumDatum 0) w i = (t.d i : ℤ)*2*w.length := by
    induction w with
    | nil => simp [wordPairing]
    | cons j w ih =>
      rw [Subsingleton.elim j i]
      change ((t.d i : ℤ) * (t.quantumDatum 0).A i i + wordPairing (t.quantumDatum 0) w i) = _
      rw [CartanDatum.diag, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  have e := t.pivotWord_pairing 0 i
  rw [h] at e
  have hn : (t.d i : ℤ) * 2 ≠ 0 := mul_ne_zero (by exact_mod_cast (t.d_pos i).ne') two_ne_zero
  have hl : t.pivotWord.length = 1 := by
    exact_mod_cast (mul_right_eq_self₀.mp e).resolve_right hn
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hl
  rw [hj, Subsingleton.elim j i]

theorem pivotal_isTraceSpherical_rankOne (ht : t.rank = 1) : (t.pivotal k).IsTraceSpherical := by
  intro X f
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let i : Fin t.rank := ⟨0,t.rank_pos⟩
  refine (t.pivotalTrace k f).trans (Eq.trans ?_ (t.pivotalRightTrace k f).symm)
  rw [pivot, t.pivotWord_eq_singleton ht i]
  simp only [specializedWord, integralWord, List.map_singleton, List.prod_singleton]
  exact t.trace_torus_eq_inv k f i

/-- All graded modules have spherical pivotal trace in rank one. -/
theorem weightPivotal_isTraceSpherical_rankOne (ht : t.rank = 1) :
    (t.weightPivotal k).IsTraceSpherical := by
  intro X f
  apply WeightModule.hom_ext
  exact t.pivotal_isTraceSpherical_rankOne k ht f.val

theorem weightPivotal_isSpherical_rankOne (ht : t.rank = 1) :
    (t.weightPivotal k).IsSpherical :=
  (t.weightPivotal_isTraceSpherical_rankOne k ht).isSpherical

end CatLib.WZW.DynkinType
