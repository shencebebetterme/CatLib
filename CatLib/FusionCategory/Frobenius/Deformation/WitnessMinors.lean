/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:42:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialFamilies

/-! # Witnessing independence by square minors
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

variable {D : Type} [Finite D] {c : D → Dual ℂ X}

theorem independent_minor [Fintype J] [DecidableEq J] {v : J → X}
    (hc : Injective (LinearMap.pi c)) :
    LinearIndependent ℂ v ↔ ∃ s : J → D, (Matrix.of fun i j => c (s i) (v j)).det ≠ 0 := by
  constructor
  · intro h
    let A : Matrix D J ℂ := Matrix.of (fun i j => c i (v j))
    have u : LinearIndependent ℂ A.col := h.map' _ (LinearMap.ker_eq_bot.mpr hc)
    obtain ⟨K,t,_,e,r⟩ := exists_linearIndependent' ℂ A.row
    let := r.finite
    let := Fintype.ofFinite K
    have d : Fintype.card J = Fintype.card K := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp u,
        linearIndependent_iff_card_eq_finrank_span.mp r,Set.finrank,Set.finrank,e,
        ← A.rank_eq_finrank_span_row,← A.rank_eq_finrank_span_cols]
    let b := Fintype.equivOfCardEq d
    let M : Matrix J J ℂ := Matrix.of fun i j => c (t (b i)) (v j)
    have k : LinearIndependent ℂ M.row := r.comp b b.injective
    exact ⟨t ∘ b,((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp k.mulVec_surjective)).ne_zero⟩
  rintro ⟨s,h⟩
  exact LinearIndependent.of_comp (LinearMap.pi (fun i => c (s i)))
    (Matrix.linearIndependent_cols_of_det_ne_zero h)

theorem higher_rank_minor [FiniteDimensional ℂ X] {u : Ω → L → X}
    (hc : Injective (LinearMap.pi c)) (h : ∀ i j, Entry x (fun z => c i (u z j)))
    (z : Ω) :
    ∃ a : Ω → ℂ, Entry x a ∧ a z ≠ 0 ∧ ∀ w, a w ≠ 0 →
      finrank ℂ (Submodule.span ℂ (range (u z))) ≤
        finrank ℂ (Submodule.span ℂ (range (u w))) := by
  obtain ⟨K,t,_,e,b⟩ := exists_linearIndependent' ℂ (u z)
  let := b.finite
  let := Fintype.ofFinite K
  obtain ⟨s,d⟩ := (independent_minor hc).mp b
  let M (w : Ω) : Matrix K K ℂ := Matrix.of fun i j => c (s i) (u w (t j))
  refine ⟨fun w => (M w).det,Entry.det (A := M) (fun i j => h _ _),d,fun w m => ?_⟩
  have li : LinearIndependent ℂ (u w ∘ t) := (independent_minor hc).mpr ⟨s,m⟩
  rw [← e]
  calc
    _ = Fintype.card K := (linearIndependent_iff_card_eq_finrank_span.mp b).symm
    _ = _ := linearIndependent_iff_card_eq_finrank_span.mp li
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (range_comp_subset_range _ _))


theorem rank_stable [FiniteDimensional ℂ X] {u : Ω → L → X}
    (hc : Injective (LinearMap.pi c)) (h : ∀ i j, Entry x (fun z => c i (u z j))) (z : Ω) :
    ∀ᶠ w in around x z, finrank ℂ (Submodule.span ℂ (range (u w))) =
      finrank ℂ (Submodule.span ℂ (range (u z))) := by
  have s : ∀ᶠ w in around x z, Specializes (x z) (x w) := by
    rw [eventually_comap]
    exact (near_specializes _).mono fun _ k w e => e.symm ▸ k
  obtain ⟨a,m,n,t⟩ := higher_rank_minor hc h z
  filter_upwards [s,m.survives n] with w v b
  refine le_antisymm ?_ (t w b)
  obtain ⟨d,e,q,y⟩ := higher_rank_minor hc h w
  exact y z (mt (e.along v) q)
end CatLib.Frobenius.Deformation
