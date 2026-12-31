/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:25:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedFanDetection
public import CatLib.FusionCategory.Frobenius.ActiveProjection

/-! # Boundary injectivity from ordered interval pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

open Disk.Cuts Chord AffineImage

section
variable {G : Type} [Group G] {B : Rep.{0} ℂ G} (b : cocycles₁ B)
    (q : Ordered r n →* Image b)

theorem detect_actual_image (surj : Surjective q)
    (detect : FanDetection ((linear b).comp q))
    (loc : ∀ i j, 0 < i → i < j → j+1 < n → ∃ v : B,
      motion b (q (meridian r n 0 j)) v = v ∧ motion b (q (meridian r n i (j+1))) v = v) :
    H1π B b = 0 := by
  let τ := (linear b).comp q
  let a := (motion b).comp q
  have act (g) (v : B) : a g v = τ g v + a g 0 := affine_formula b (q g) v
  let c : cocycles₁ (Rep.of τ) :=
    ⟨fun g => -a g 0,(mem_cocycles₁_iff _).mpr fun g h => by
      change -a (g*h) 0 = τ g (-a h 0) + -a g 0
      rw [map_mul,Equiv.Perm.mul_apply,act,map_neg,neg_add]⟩
  have fix (g) (v : B) (h : a g v = v) : τ g v - v = c g := by
    rw [act] at h
    change τ g v - v = -a g 0
    rw [eq_sub_of_add_eq h]
    abel
  have zero : H1π _ c = 0 := by
    apply detect c
    intro i j hi ij jn
    obtain ⟨v,x,y⟩ := loc i j hi ij jn
    exact ⟨v,fix _ _ x,fix _ _ y⟩
  obtain ⟨v,hv⟩ := (H1π_eq_zero_iff c).mp zero
  refine (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => ?_⟩
  obtain ⟨u,hu⟩ := surj (send b g)
  have e : linear b (q u) v - v = -motion b (q u) 0 := congrFun hv u
  rw [hu,send_apply,map_zero,zero_sub,neg_neg] at e
  exact e

/-- A detector for a representation with the same linear image suffices.
The affine image may be infinite even when the linear image is finite. -/
theorem detect_image (surj : Surjective q)
    (detect : ∀ τ : Representation ℂ (Ordered r n) B,
      Set.range τ = Set.range B.ρ → FanDetection τ)
    (loc : ∀ i j, 0 < i → i < j → j+1 < n → ∃ v : B,
      motion b (q (meridian r n 0 j)) v = v ∧ motion b (q (meridian r n i (j+1))) v = v) :
    H1π B b = 0 := by
  let τ := (linear b).comp q
  have same : Set.range τ = Set.range B.ρ := by
    ext T
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨g,hg⟩ := onto b (q x)
      exact ⟨g,congrArg (linear b) hg⟩
    rintro ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := surj (send b g)
    exact ⟨x,congrArg (linear b) hx⟩
  exact detect_actual_image b q surj (detect τ same) loc

end

variable {A : Finset ℕ}

theorem joint_of_active_fans (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible)
    (detect : ∀ τ : Representation ℂ (Ordered r A.card) B,
      τ.comp (Delete.active r ok) = B.ρ → FanDetection τ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  have nt := nontrivial_of_failure B ok size b hb bad
  obtain ⟨q,u,v⟩ := Delete.factor ok (by omega) (send b) (onto b) (AffineImage.central b irr nt bad)
  let e := ((Finset.Icc 1 A.card).orderIsoOfFin (k := A.card) (by
    rw [Nat.card_Icc]; omega)).symm.trans (A.orderIsoOfFin rfl)
  apply bad
  apply detect_actual_image b q u (detect _ (congrArg ((linear b).comp) v))
  intro i j hi ij jn
  let a : Finset.Icc 1 A.card := ⟨A.card-(j+1),Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  let c : Finset.Icc 1 A.card := ⟨A.card-j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  let d : Finset.Icc 1 A.card := ⟨A.card-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  let t : Finset.Icc 1 A.card := ⟨A.card,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  let U : Finset ℕ := {(e a).val,(e c).val,(e d).val,(e t).val}
  have card : U.card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_three)
  obtain ⟨w,hw⟩ := local_edges B b ok size hb U (by omega)
  have fix (p l : Finset.Icc 1 A.card) (h : p < l) (hp : (e p).val ∈ U)
      (hl : (e l).val ∈ U) :
      motion b (q (projection r _ (between A.card p l))) w = w := by
    rw [← Delete.active_edge e r ok h,← MonoidHom.comp_apply q (Delete.active r ok),v,send_apply]
    have h' := hw _ _ (e.strictMono h) hp hl
    unfold Solves at h'
    rw [← h',sub_sub_cancel]
  refine ⟨w,?_,?_⟩
  · exact fix c t (show A.card-j < A.card from by omega) (by simp [U]) (by simp [U])
  exact fix a d (show A.card-(j+1) < A.card-i from by omega) (by simp [U]) (by simp [U])

theorem joint_of_fans (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible)
    (detect : ∀ τ : Representation ℂ (Ordered r A.card) B,
      Set.range τ = Set.range B.ρ → FanDetection τ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  apply joint_of_active_fans ok size B irr
  intro τ same
  apply detect
  rw [← same]
  exact ((Delete.active_onto r ok).range_comp τ).symm

end Association

end CatLib.Frobenius.Growth
