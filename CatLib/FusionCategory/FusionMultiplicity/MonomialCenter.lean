/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:12:19 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialCrossing
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # A scalar hexagon for half-braidings permuting homogeneous lines -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.MonomialCrossing
open CategoryTheory MonoidalCategory FusionChannels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : Rules I Unit}
    (P : MonomialCrossing N k) (D : N.Recoupling k)
local notation "X" => P.carrier

def Hexagon : Prop := ∀ a, a ∈ P.support → ∀ b c d i j,
    (∑ t, D.F a b c d (i,(),()) (t,(),()) * P.R a t d *
      D.F b c (P.σ c (P.σ b a)) d (t,(),()) (j,(),())) =
    P.R a b i * D.F b (P.σ b a) c d (i,(),()) (j,(),()) * P.R (P.σ b a) c j

/-- It suffices to check the scalar identity for admissible endpoints. -/
theorem of_admissible (h : ∀ a, a ∈ P.support → ∀ b c d i j,
    N.allows a b i () → N.allows i c d () →
    N.allows c (P.σ c (P.σ b a)) j () → N.allows b j d () →
    (∑ t, D.F a b c d (i,(),()) (t,(),()) * P.R a t d *
      D.F b c (P.σ c (P.σ b a)) d (t,(),()) (j,(),())) =
    P.R a b i * D.F b (P.σ b a) c d (i,(),()) (j,(),()) * P.R (P.σ b a) c j) :
    P.Hexagon D := by
  intro a ha b c d i j
  by_cases ok : N.allows a b i () ∧ N.allows i c d () ∧
      N.allows c (P.σ c (P.σ b a)) j () ∧ N.allows b j d ()
  · exact h a ha b c d i j ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  have zero : D.F b (P.σ b a) c d (i,(),()) (j,(),()) = 0 := by
    by_contra hn
    apply ok
    rw [P.channel a ha, ← P.channel _ (P.mem b a ha)]
    simpa [leftValid,rightValid,and_assoc] using D.supportF _ _ _ _ _ _ hn
  rw [zero,mul_zero,zero_mul]
  apply Finset.sum_eq_zero
  intro t _
  by_cases l : D.F a b c d (i,(),()) (t,(),()) = 0
  · rw [l,zero_mul,zero_mul]
  by_cases r : D.F b c (P.σ c (P.σ b a)) d (t,(),()) (j,(),()) = 0
  · rw [r,mul_zero]
  exfalso
  apply ok
  simpa [leftValid,rightValid,and_assoc] using
    And.intro (D.supportF _ _ _ _ _ _ l).1 (D.supportF _ _ _ _ _ _ r).2

theorem assoc (U V W : GradedVec k I) (a b c d i : I)
    (x : Fiber U a) (y : Fiber V b) (z : Fiber W c) :
    component (assocHom D U V W) d (N.pure _ W i c d () (N.pure U V a b i () x y) z) =
      ∑ j, D.F a b c d (i,(),()) (j,(),()) • N.pure U _ a j d () x (N.pure V W b c j () y z) := by
  rw [assocHom_pure]
  simp [Path,Fintype.sum_prod_type]

theorem hexagon (h : P.Hexagon D) (Y Z : GradedVec k I) :
    assocHom D X Y Z ≫ P.cross (N.tensor Y Z) ≫ assocHom D Y Z X =
      N.tensorHom (P.cross Y) (𝟙 Z) ≫ assocHom D Y X Z ≫ N.tensorHom (𝟙 Y) (P.cross Z) := by
  apply N.leftTriple_hom_ext
  rintro a b c d i ⟨⟩ ⟨⟩ x y z
  by_cases ha : a ∈ P.support
  · rw [← P.span a x]
    simp only [component_comp, map_smul, LinearMap.smul_apply]
    congr 1
    simp only [assoc, P.cross_v _ a _ _ ha, P.cross_v _ _ _ _ (P.mem b a ha),
      map_sum, map_smul, tensorHom_pure, component_id, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    have move (t : I) :
        D.F a b c d (i,(),()) (t,(),()) •
          (P.R a t d • component (assocHom D Y Z X) d
            (N.pure _ X t (P.σ t a) d () (N.pure Y Z b c t () y z) (P.v _))) =
        D.F a b c d (i,(),()) (t,(),()) •
          (P.R a t d • component (assocHom D Y Z X) d
            (N.pure _ X t (P.σ c (P.σ b a)) d () (N.pure Y Z b c t () y z) (P.v _))) := by
      by_cases q : N.allows b c t () = true
      · exact congrArg (fun l => D.F a b c d (i,(),()) (t,(),()) •
          (P.R a t d • component (assocHom D Y Z X) d
            (N.pure _ X t l d () (N.pure Y Z b c t () y z) (P.v l)))) (P.mul b c t q a)
      · simp [pure,q]
    simp only [assoc,Finset.smul_sum,smul_smul,← mul_assoc] at move
    simp_rw [move]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, h a ha]
  · simp [P.off ha x]

/-- The numerical data determine an actual object of the Drinfeld center. -/
def central (h : P.Hexagon D) : Center D.Space :=
  ⟨P.carrier, {
    β := P.iso
    naturality := P.naturality
    monoidal Y Z := by
      apply (cancel_epi (α_ (show D.Space from P.carrier) Y Z).hom).mp
      apply (cancel_mono (α_ Y Z (show D.Space from P.carrier)).hom).mp
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
      exact P.hexagon D h Y Z }⟩

end CatLib.FusionMultiplicity.Rules.MonomialCrossing
