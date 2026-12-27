/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:48:53 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.LastTurn

/-! # Comparison of geometric and algebraic combing

The projection of the Artin semidirect product is induced by erasing the last point.
Thus the free subgroup of algebraic combing corresponds precisely to the motions of
the last point in the punctured plane.
-/

@[expose] public section

open Equiv Function CatLib.ArtinBraid CatLib.ArtinBraid.Combing
open scoped SemidirectProduct

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m : ℕ}

lemma erases_incl (β : GroupOn (m+1)) :
    Erases (artinStrands (m+1) (GroupOn.inclSucc _ β)) (artinEquiv m β) := by
  change Erases (strandMulEquiv _ (artinEquiv _ _)) _
  rw [← adjoinLoops_artinEquiv]
  exact erases_adjoin _

lemma erases_free_letter (k : Fin (m+1)) :
    Erases (artinStrands (m+1) (freeToBraid (m+1) (FreeGroup.of k))) 1 := by
  by_cases h : k.val = m
  · obtain rfl : k = Fin.last m := Fin.ext h
    rw [← combing_symm_inl,combing_symm_inl_of]
    exact (show Erases (artinStrands (m+1) (Pure.A _ _)) 1 from by
      erw [Pure.A_adjacent (n := m+2) (Fin.last m)]
      exact erases_last_square m)
  let i : Fin m := ⟨k.val,by omega⟩
  let β := GroupOn.σ (n := m+1) i
  have e : GroupOn.inclSucc _ β * freeToBraid (m+1) (FreeGroup.of k) *
      (GroupOn.inclSucc _ β)⁻¹ = freeToBraid (m+1) (FreeGroup.of i.succ) := by
    have d := gen_mul_freeToBraid_of (n := m+1) i i.castSucc
    erw [FreeGroup.artinInvHom_of_left,adjacent_eq (n := m+2) i.castSucc] at d
    unfold β
    rw [GroupOn.inclSucc_σ_castSucc]
    exact d
  have hdec : m - i.succ.val < m - k.val := by simp [i]; omega
  have ih := erases_free_letter i.succ
  rw [show freeToBraid (m+1) (FreeGroup.of k) =
    GroupOn.inclSucc _ β⁻¹ * freeToBraid (m+1) (FreeGroup.of i.succ) * GroupOn.inclSucc _ β by
      rw [← e,map_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
        mul_assoc,inv_mul_cancel,mul_one],map_mul,map_mul]
  simpa only [map_inv,inv_mul_cancel,mul_one,one_mul] using
    ((erases_incl β⁻¹).mul ih).mul (erases_incl β)
termination_by m - k.val
decreasing_by exact hdec

lemma pureEquiv_symm_strands (a : (endpointPerm (m+1)).ker) :
    toStrands _ ((pureEquiv m).symm a) = artinStrands m a.val := by
  apply (artinStrands m).symm.injective
  rw [MulEquiv.symm_apply_apply]
  exact congrArg Subtype.val ((pureEquiv m).apply_symm_apply a)

theorem eraseStrand_combing_inl (x : FreeGroup (Fin (m+1))) :
    eraseStrand (m+1) ((combing (m+1)).symm (SemidirectProduct.inl x)) = 1 := by
  have h : (eraseStrand (m+1)).comp ((combing (m+1)).symm.toMonoidHom.comp
      SemidirectProduct.inl) = 1 := by
    apply FreeGroup.ext_hom
    intro k
    apply forget_injective
    rw [MonoidHom.one_apply,map_one]
    apply Erases.unique (erases_pure _)
    change Erases (toStrands _ ((pureEquiv _).symm ((ArtinBraid.combing _).symm
      (SemidirectProduct.inl (FreeGroup.of k))))) _
    rw [pureEquiv_symm_strands,combing_symm_inl]
    exact erases_free_letter k
  exact DFunLike.congr_fun h x

theorem combing_symm_inr_adjoin (a : PureLoops (m+1)) :
    (combing (m+1)).symm (SemidirectProduct.inr (pureEquiv m a)) =
      adjoinStrand (m+1) a := by
  apply (pureEquiv (m+1)).injective
  rw [pureEquiv_adjoin]
  change pureEquiv _ ((pureEquiv _).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext (combing_symm_inr (m+1) _)

theorem combing_right (a : PureLoops (m+2)) :
    (combing (m+1) a).right = pureEquiv m (eraseStrand _ a) := by
  obtain ⟨⟨x,b⟩,rfl⟩ := (combing (m+1)).symm.surjective a
  obtain ⟨a,rfl⟩ := (pureEquiv m).surjective b
  rw [MulEquiv.apply_symm_apply,SemidirectProduct.mk_eq_inl_mul_inr,map_mul,
    combing_symm_inr_adjoin,map_mul,erase_adjoin,eraseStrand_combing_inl,one_mul]
  simp

theorem mem_fibreHom_range_iff (a : PureLoops (m+2)) :
    a ∈ (fibreHom (m+1)).range ↔ (combing (m+1) a).right = 1 := by
  rw [← ker_eraseStrand,MonoidHom.mem_ker,combing_right,map_eq_one_iff _ (pureEquiv m).injective]

end
end CatLib.PlaneConfiguration
