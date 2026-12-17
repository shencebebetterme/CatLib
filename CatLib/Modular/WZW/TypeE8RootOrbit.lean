/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:11:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Vector
public import CatLib.Modular.WZW.TypeE8Shift
public import CatLib.Modular.WZW.AdjointPhase

/-! # The signed E₈ letters are exactly the coroots

The support of the adjoint module is Weyl invariant. Every nonzero
letter therefore reaches the unique dominant letter, the highest root.
Conversely, simple coroots are among the letters, so reflection induction
places every coroot in the same table.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup.Lusztig RootPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
local notation "J" => Bool × Fin 120
local notation "Z" => Equiv.symm (dynkinCoordinates E₈)
local notation "R" => rootPairing E₈ ℝ
local notation "D" => adjoint (k := 2) le_rfl

private theorem point_zero : (Z) 0 = 0 := by
  have h := E₈.lattice_add 0 0
  rw [add_zero,left_eq_add] at h
  exact h

theorem point_neg (x : Fin 8 → ℤ) : (Z) (-x) = -(Z) x := by
  rw [eq_neg_iff_add_eq_zero,← lattice_add,neg_add_cancel,point_zero]

theorem onLattice_step (w : E₈.WeylGroup) (j : J) :
    ∃ u : J, E₈.onLattice w ((Z) (step j)) = (Z) (step u) := by
  obtain ⟨i,hi,_⟩ := adjoint_step_index (k := 2) le_rfl j
  obtain ⟨e,he⟩ := E₈.onLattice_word_exists 2 (D).alcoveModule (D).alcoveModule_integral w
  have ne : e ((D).alcoveModule.p.basis i) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr ((D).alcoveModule.p.basis.ne_zero i)
  obtain ⟨l,hl⟩ := degree_of_proj (D).integrableModule (he i) ne
  change (D).alcoveModule.p.degree l = E₈.dynkinCoordinates
    (E₈.onLattice w ((Z) ((D).alcoveModule.p.degree i))) at hl
  rw [hi] at hl
  have p := E₈.dynkinCoordinates.eq_symm_apply.mpr hl.symm
  rcases adjoint_support (k := 2) le_rfl l with h|⟨u,h⟩
  · rw [h,point_zero] at p
    have hz := congrArg (E₈.onLattice w⁻¹) p
    rw [← onLattice_mul,inv_mul_cancel,onLattice_one] at hz
    have z : E₈.onLattice w⁻¹ 0 = 0 := Subtype.ext (map_zero _)
    exact (step_ne_zero j ((Z).injective (hz.trans (z.trans point_zero.symm)))).elim
  · exact ⟨u,p.trans (congrArg (Z) h)⟩

theorem step_coroot (j : J) : ∃ i : (E₈.realisation ℝ).idx, (R).coroot i = ((Z) (step j)).val := by
  obtain ⟨w,hw,_⟩ := E₈.dominant_representative ((Z) (step j))
  obtain ⟨u,he⟩ := onLattice_step w j
  rw [he,Equiv.apply_symm_apply] at hw
  have dom : ∀ v : J, (∀ i : Fin 8, 0 ≤ step v i) → v = (true,0) := by decide +kernel
  rw [dom u hw,← adjoint_degree (k := 2) le_rfl] at he
  change E₈.onLattice w ((Z) (step j)) = (D).vector at he
  rw [Weight.adjoint_vector _ rfl] at he
  have ew := congrArg (E₈.onLattice w⁻¹) he
  rw [← onLattice_mul,inv_mul_cancel,onLattice_one] at ew
  rw [ew]
  obtain ⟨g,hg⟩ := E₈.weylEquiv.surjective w⁻¹
  rw [← hg]
  change ∃ i, (R).coroot i = (E₈.weylEquiv g).val ((R).coroot E₈.highestIndex)
  rw [weylEquiv,LieTheory.Affine.weylCoweightEquiv_val,
    RootPairing.Equiv.coweightEquiv_apply,RootPairing.Hom.coroot_coweightMap_apply]
  exact ⟨_,rfl⟩

theorem coroot_step (i : (E₈.realisation ℝ).idx) : ∃ j : J, (R).coroot i = ((Z) (step j)).val := by
  have refl (i l : (E₈.realisation ℝ).idx) (hi : ∃ j : J, (R).coroot i = ((Z) (step j)).val) :
      ∃ j : J, (R).coroot ((R).reflectionPerm l i) = ((Z) (step j)).val := by
    obtain ⟨j,hj⟩ := hi
    obtain ⟨u,hu⟩ := onLattice_step (E₈.weylEquiv (weylGroup.ofIdx (R) l)) j
    refine ⟨u,?_⟩
    rw [← hu,coroot_reflectionPerm,hj,← E₈.weylEquiv_reflection l]
    rfl
  refine (E₈.base ℝ).induction_reflect i (fun j => refl j j) ?_ (fun j l e _ => refl j l e)
  intro j hj
  obtain ⟨l,hl⟩ := (E₈.simpleIndex ℝ).surjective ⟨j,hj⟩
  have se : ∀ m : Fin 8, step (true,⟨119-m.val,by omega⟩) = E₈.cartan m := by decide +kernel
  refine ⟨(true,⟨119-l.val,by omega⟩),?_⟩
  rw [← show (E₈.simpleIndex ℝ l).val = j from congrArg Subtype.val hl,simple_coroot,
    se,lattice_simple,(show ∀ l, E₈.corootScale l = 1 by decide) l]
  simp

end CatLib.WZW.TypeE8
