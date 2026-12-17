/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:28:14 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleSections
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import Mathlib.GroupTheory.Index

/-! # Dimensions of transferred twisted subgroup algebras

The homogeneous lines are indexed by pairs (a,xH) with x⁻¹ax ∈ F.
Counting by coset instead gives [G:H]|F|. The coordinate description and
the count work in all characteristics, before passage to FP dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory FusionCenter
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The supporting cosets xH in the degree a fibre. -/
abbrev activeCosets (a : G) := {q : G ⧸ P.H // P.active a q.out}

theorem out_mem (x : G) :
    (QuotientGroup.mk x : G ⧸ P.H).out⁻¹ * x ∈ P.H :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' _)

/-- Extend a family of scalars on the active cosets by the transition rule. -/
def extend (a : G) (v : P.activeCosets a → k) : P.transferFiber a := by
  let w : G ⧸ P.H → k := fun q => if ha : P.active a q.out then v ⟨q,ha⟩ else 0
  refine ⟨fun x => let q : G ⧸ P.H := QuotientGroup.mk x
                   (P.transition a q.out (q.out⁻¹*x) : k) * w q, ?_, ?_⟩
  · intro x hx
    let q : G ⧸ P.H := QuotientGroup.mk x
    have ne : ¬ P.active a q.out := fun ha =>
      hx (by simpa only [q,mul_inv_cancel_left] using (P.active_mul_iff a q.out (P.out_mem x)).mpr ha)
    change _ * w q = 0
    rw [show w q = 0 from dite_eq_right ne,mul_zero]
  · intro x t ht
    dsimp only
    rw [QuotientGroup.mk_mul_of_mem x ht]
    let q : G ⧸ P.H := QuotientGroup.mk x
    by_cases ha : P.active a q.out
    · have e := P.transition_comp h ha (P.out_mem x) ht
      change P.transition a q.out (q.out⁻¹*x) * P.transition a (q.out*(q.out⁻¹*x)) t =
        P.transition a q.out (q.out⁻¹*x*t) at e
      rw [mul_inv_cancel_left,mul_assoc] at e
      rw [← e,Units.val_mul,mul_comm (P.transition a q.out _ : k),mul_assoc]
    · rw [show w (QuotientGroup.mk x) = 0 from dite_eq_right ha,mul_zero,mul_zero,mul_zero]

/-- Evaluation at one representative of each active coset gives all coordinates. -/
def coordinates (a : G) : P.transferFiber a ≃ₗ[k] (P.activeCosets a → k) where
  toFun f q := f.val q.val.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := P.extend h a
  left_inv f := by
    apply Subtype.ext
    funext x
    let q : G ⧸ P.H := QuotientGroup.mk x
    change (P.transition a q.out (q.out⁻¹*x) : k) *
      (if _ha : P.active a q.out then f.val q.out else 0) = f.val x
    have e := f.property.2 q.out _ (P.out_mem x)
    change f.val (q.out*(q.out⁻¹*x)) = _ at e
    rw [mul_inv_cancel_left] at e
    split
    · exact e.symm
    · next ne => rw [← f.property.1 q.out ne]; exact e.symm
  right_inv v := by
    funext ⟨q,hq⟩
    dsimp only [extend]
    rw [QuotientGroup.out_eq',inv_mul_cancel,P.transition_one n hq,Units.val_one,
      one_mul,dite_eq_left hq]

/-- Reindex the lines (a,xH) by (xH,x⁻¹ax). -/
def lineEquiv : (Σ a, P.activeCosets a) ≃ (G ⧸ P.H) × P.F :=
  Equiv.ofBijective (fun z => (z.2.val,⟨rightConjugation z.2.val.out z.1,z.2.property⟩)) (by
    constructor
    · rintro ⟨a,q,ha⟩ ⟨b,r,hb⟩ e
      obtain ⟨eq,ef⟩ := Prod.mk.inj e
      change q = r at eq
      subst r
      have ab : a = b := (rightConjugation q.out).injective (congrArg Subtype.val ef)
      subst b
      rfl
    · rintro ⟨q,f⟩
      let a := (rightConjugation q.out).symm f
      have eq : rightConjugation q.out a = f.val := (rightConjugation q.out).apply_symm_apply _
      exact ⟨⟨a,q,show rightConjugation q.out a ∈ P.F from eq.symm ▸ f.property⟩,
        Prod.ext rfl (Subtype.ext eq)⟩)

variable [Fintype G]

include h n in
/-- The ordinary dimension ∑_a dim A_a = [G:H]|F|. -/
theorem totalDimension :
    ∑ a, Module.finrank k (P.transferFiber a) = P.H.index * Nat.card P.F := by
  have dims (a : G) : Module.finrank k (P.transferFiber a) = Fintype.card (P.activeCosets a) :=
    (P.coordinates h n a).finrank_eq.trans (Module.finrank_pi _)
  simp_rw [dims]
  rw [← Fintype.card_sigma,Fintype.card_congr P.lineEquiv,Fintype.card_prod,
    Subgroup.index_eq_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

attribute [local instance] centerRigid FusionCategory.center

/-- In Z(Vec_G^ω), FPdim A(H,F,γ,ε) = [G:H]|F|. -/
theorem fpDim [IsAlgClosed k] [CharZero k] :
    fusionFPDim k (P.centerObject h n) = (P.H.index : ℝ) * Nat.card P.F := by
  rw [← fpDim_center_underlying (k := k),TwistedGradedVec.fpDim_eq_sum,
    ← Nat.cast_sum,← Nat.cast_mul]
  exact congrArg Nat.cast (P.totalDimension h n)

end CatLib.TwistedEtaleDatum
