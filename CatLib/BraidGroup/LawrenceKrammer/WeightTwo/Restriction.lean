/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:47:05 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Power
public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Homology

/-! # Restriction of the Verma braid representation to highest weight vectors

The full action restricts to the kernel of the raising operator at weight sⁿ q⁻⁴.
The homological comparison identifies this particular restriction, with no scalar
twist, over the given field of generic parameters.
-/

@[expose] public section
noncomputable section

namespace CatLib.LawrenceKrammer.WeightTwo

open QuantumSL2 QuantumSL2.Verma ArtinBraid DiscBraid TensorProduct
open scoped TensorProduct

variable {k : Type*} [Field k] {n : ℕ} {q : kˣ} (s : kˣ)
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)

variable (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

theorem act_D (i : Fin (n-1)) (j : Fin n) :
    (powerBraid s hq n (GroupOn.σ i)).val (realize s n (D j.val)) =
      realize s n (crossing q s i (D j.val)) := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i.val+1,by omega⟩
  have ha : a.val = i := rfl
  have hb : b.val = i.val+1 := rfl
  rw [realize_D, crossing_D,crossDouble,← hb,← ha]
  split_ifs with h h'
  · obtain rfl := (Fin.ext h : a = j)
    rw [realize_D]
    exact act_aa s hq i _ _ ha hb
  · obtain rfl := (Fin.ext h' : b = j)
    simp only [map_add,map_smul,realize_D,realize_W]
    exact act_bb s hq i _ _ ha hb
  · rw [realize_D]
    exact act_disjoint s hq i a b ha hb j j (by omega) (by omega) (by omega) (by omega)

theorem act_W (i : Fin (n-1)) (j l : Fin n) (hjl : j < l) :
    (powerBraid s hq n (GroupOn.σ i)).val (realize s n (W j.val l.val)) =
      realize s n (crossing q s i (W j.val l.val)) := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i.val+1,by omega⟩
  have ha : a.val = i := rfl
  have hb : b.val = i.val+1 := rfl
  rw [realize_W, crossing_W,crossMixed]
  dsimp only
  rw [← hb,← ha]
  split_ifs with h h' h'' hb' ha' <;> simp only [map_smul,map_add,realize_W,realize_D]
  · have hj : j = b := Fin.ext h.symm
    rw [hj]
    exact act_second s hq i a b ha hb l (by omega) (by omega)
  · rw [show j = a from Fin.ext h'.symm, show l = b from Fin.ext h''.symm]
    exact act_ab s hq i a b ha hb
  · rw [show j = a from Fin.ext h'.symm]
    exact act_first s hq i a b ha hb l (by omega) (by omega)
  · rw [show l = b from Fin.ext hb'.symm, second_comm s j b, second_comm s j a]
    exact act_second s hq i a b ha hb j (by omega) (by omega)
  · rw [show l = a from Fin.ext ha'.symm, second_comm s j a, second_comm s j b]
    exact act_first s hq i a b ha hb j (by omega) (by omega)
  · exact act_disjoint s hq i a b ha hb j l (by omega) (by omega) (by omega) (by omega)

theorem realize_crossing (i : Fin (n-1)) (hr : raiseTwoCoeff q s ≠ 0)
    (v : highest q s n) :
    (powerBraid s hq n (GroupOn.σ i)).val (realize s n v.val) =
      realize s n (crossing q s i v.val) := by
  obtain ⟨x,rfl⟩ := (equiv hr n).surjective v
  rw [equiv_apply,emb_apply]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_smul,lift_single,map_sub,map_add,← act_D s hq i p.val.1,
    ← act_D s hq i p.val.2,← act_W s hq i _ _ p.property]

/-- The full braiding restricted to the weight-two highest space is the local
crossing action. -/
theorem powerBraid_restrict (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0)
    (g : GroupOn n) (x : tensorHighest q s n) :
    ((tensorBraid hd hr n g).val x).val = (powerBraid s hq n g).val x.val := by
  refine intertwines_of_generator (tensorBraid hd hr n) (powerBraid s hq n)
    (fun x => x.val) ?_ g x
  intro i v
  obtain ⟨w,rfl⟩ := (tensorEquiv q s hd hr n).surjective v
  change ((tensorBraid hd hr n (GroupOn.σ i)).val (tensorEquiv q s hd hr n w)).val =
    (powerBraid s hq n (GroupOn.σ i)).val (tensorEquiv q s hd hr n w).val
  rw [tensorBraid_σ,tensorEquiv_apply,realize_crossing s hq i hr]

variable {s} [CharZero k]

theorem generic_ne_one (hind : AlgebraicIndependent ℚ ![Q,S]) :
    ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := by
  intro m hm e
  apply hm
  exact pow_injective hind (by simpa using congrArg (fun u : kˣ => (u : k)) e)

/-- The action indexed from the left, as in the usual Artin presentation. -/
def restrictedBraid (hind : AlgebraicIndependent ℚ ![Q,S]) (n : ℕ) :
    GroupOn n →* (Module.End k (tensorHighest q s n))ˣ :=
  (tensorBraid (denominator_ne hind) (raiseTwoCoeff_ne_zero hind) n).comp
    (MulAut.conj (garside n)⁻¹).toMonoidHom

theorem restrictedBraid_apply (hind : AlgebraicIndependent ℚ ![Q,S])
    (g : GroupOn n) (x : tensorHighest q s n) :
    ((restrictedBraid hind n g).val x).val = (Verma.braid s (generic_ne_one hind) n g).val x.val := by
  rw [restrictedBraid, MonoidHom.comp_apply,powerBraid_restrict s (generic_ne_one hind)]
  rw [powerBraid,MonoidHom.comp_apply]
  have h : MulAut.conj (garside n) (MulAut.conj (garside n)⁻¹ g) = g := by simp [← mul_assoc]
  exact congrArg (fun y => (Verma.braid s (generic_ne_one hind) n y).val x.val) h

/-- On every generator, the restriction is literally the two-site R-matrix. -/
theorem restrictedBraid_σ (hind : AlgebraicIndependent ℚ ![Q,S])
    (i : Fin (n-1)) (x : tensorHighest q s n) :
    ((restrictedBraid hind n (GroupOn.σ i)).val x).val =
      TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) x.val := by
  rw [restrictedBraid_apply,Verma.braid_σ]

private theorem conjugate_intertwiner {L G M N : Type*} [Field L] [Group G]
    [AddCommMonoid M] [AddCommMonoid N] [Module L M] [Module L N]
    (σ : G → Module.End L M) (ρ : G →* (Module.End L N)ˣ) (a : G)
    (e : M ≃ₗ[L] N) (he : ∀ g x, e (σ g x) = (ρ g).val (e x)) :
    ∃ u : M ≃ₗ[L] N, ∀ g x, u (σ g x) = (ρ (MulAut.conj a g)).val (u x) := by
  let u := LinearEquiv.ofBijective (ρ a).val ((Module.End.isUnit_iff _).mp (ρ a).isUnit)
  refine ⟨e.trans u,fun g x => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,he]
  have hg : ρ a * ρ g = ρ (MulAut.conj a g) * ρ a := by
    rw [← map_mul,← map_mul,MulAut.conj_apply,inv_mul_cancel_right]
  exact congrArg (fun y : (Module.End L N)ˣ => y.val (e x)) hg

/-- Agreement with the left-indexed Artin action over the original field. -/
theorem homology_equiv_restrictedBraid (hind : AlgebraicIndependent ℚ ![Q,S]) (m : ℕ) :
    letI : Algebra DeckRing k := (laurentEval (s⁻¹ ^ 2) (-q ^ 2)).toAlgebra
    ∃ e : k ⊗[DeckRing] coverHomology (standardPunctures (m+1)) 2 ≃ₗ[k] tensorHighest q s (m+1),
      ∀ (g : GroupOn (m+1)) x,
        e (((coverHomologyRep _ 2 (toDisc m g)).val.baseChange k) x) =
          (restrictedBraid hind (m+1) g).val (e x) := by
  let : Algebra DeckRing k := (laurentEval (s⁻¹ ^ 2) (-q ^ 2)).toAlgebra
  obtain ⟨e,he⟩ := homology_equiv_highestWeight hind m
  exact conjugate_intertwiner (fun g => (coverHomologyRep _ 2 (toDisc m g)).val.baseChange k)
    (tensorBraid (denominator_ne hind) (raiseTwoCoeff_ne_zero hind) (m+1))
    (garside (m+1))⁻¹ e he

/-- The normalized isomorphism over every extension of the parameter field.
In particular it holds over an algebraic closure, with scalar factor one. -/
theorem lkb_equiv_highestWeight (hind : AlgebraicIndependent ℚ ![Q,S])
    (F : Type*) [Field F] [Algebra k F] (m : ℕ) :
    letI : Algebra DeckRing F :=
      ((algebraMap k F).comp (laurentEval (s⁻¹ ^ 2) (-q ^ 2))).toAlgebra
    ∃ e : F ⊗[DeckRing] coverHomology (standardPunctures (m+1)) 2 ≃ₗ[F]
        F ⊗[k] tensorHighest q s (m+1),
      ∀ (i : Fin m), e.toLinearMap ∘ₗ
          (coverHomologyRep (standardPunctures (m+1)) 2
            (QuotientGroup.mk (halfTwist (m+1) i))).val.baseChange F =
        (restrictedBraid hind (m+1) (GroupOn.σ i)).val.baseChange F ∘ₗ e.toLinearMap := by
  let : Algebra DeckRing k := (laurentEval (s⁻¹ ^ 2) (-q ^ 2)).toAlgebra
  let : Algebra DeckRing F :=
    ((algebraMap k F).comp (laurentEval (s⁻¹ ^ 2) (-q ^ 2))).toAlgebra
  have : IsScalarTower DeckRing k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨e,he⟩ := homology_equiv_restrictedBraid hind m
  let H := coverHomology (standardPunctures (m+1)) 2
  let a := AlgebraTensorModule.cancelBaseChange DeckRing k F F H
  refine ⟨a.symm.trans (e.baseChange k F _ _), fun i => ?_⟩
  let r := (coverHomologyRep (standardPunctures (m+1)) 2
    (QuotientGroup.mk (halfTwist (m+1) i))).val
  let t := (restrictedBraid hind (m+1) (GroupOn.σ i)).val
  have h : e.toLinearMap ∘ₗ r.baseChange k = t ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    have v := he (GroupOn.σ i) x
    rw [toDisc_generator] at v
    exact v
  have hb := congrArg (LinearMap.baseChange F) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,LinearMap.baseChange_baseChange] at hb
  apply LinearMap.ext
  intro x
  have hb' := LinearMap.congr_fun hb (a.symm x)
  simpa only [LinearMap.comp_apply,H,DeckRing,a,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearEquiv.coe_trans,LinearEquiv.coe_baseChange,r,t] using hb'

end CatLib.LawrenceKrammer.WeightTwo
end
