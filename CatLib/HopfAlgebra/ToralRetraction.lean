/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:35:21 +08:00
-/
module

public import CatLib.HopfAlgebra.BalancedProjections
public import CatLib.HopfAlgebra.GroupLikeEmbedding

/-! # Splitting a torus by restriction of characters -/

@[expose] public section
noncomputable section
namespace CatLib.ToralRetraction
open Coalgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k Γ B C : Type*} [Field k] [Group Γ] [Ring B] [HopfAlgebra k B]
    [Ring C] [HopfAlgebra k C]
local notation "T" => MonoidAlgebra k Γ

def restriction (t : T →ₐc[k] C) : WithConv (C →ₗ[k] k) →ₐ[k] (Γ → k) where
  toFun f g := f.ofConv (t (MonoidAlgebra.of k Γ g))
  map_one' := by
    funext g
    rw [LinearMap.convOne_apply,CoalgHomClass.counit_comp_apply,
      (MonoidAlgebra.isGroupLikeElem_of (R := k) g).counit_eq_one,map_one]
    rfl
  map_mul' a b := by
    funext g
    have e : IsGroupLikeElem k (t (MonoidAlgebra.of k Γ g)) :=
      (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) g).map t
    rw [LinearMap.convMul_apply,e.comul_eq_tmul_self,TensorProduct.map_tmul,LinearMap.mul'_apply]
    rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    funext g
    rw [Algebra.algebraMap_eq_smul_one,ofConv_smul,LinearMap.smul_apply,
      LinearMap.convOne_apply,CoalgHomClass.counit_comp_apply,
      (MonoidAlgebra.isGroupLikeElem_of (R := k) g).counit_eq_one,map_one]
    simp

theorem restriction_surj (t : T →ₐc[k] C) (ht : Function.Injective t) :
    Function.Surjective (restriction t) := by
  intro f
  let b := MonoidAlgebra.basis Γ k
  obtain ⟨a,ha⟩ := LinearMap.dualMap_surjective_of_injective
    (show Function.Injective t.toLinearMap from ht) (b.constr k f)
  refine ⟨toConv a,funext fun g => ?_⟩
  exact (LinearMap.congr_fun ha (b g)).trans (b.constr_basis k f g)

variable {ι : Type*} (s : MonoidAlgebra k Γ →ₐc[k] B) (X : ι → B)
    (gen : Algebra.adjoin k (Set.range (s ∘ MonoidAlgebra.of k Γ) ∪ Set.range X) = ⊤)
    (sk : ∀ i, ∃ g h : GroupLike k B, IsSkewPrimitiveElem k g.val h.val (X i))

include gen in
theorem toral_surj (f : B →ₐ[k] (Γ → k)) (hf : Function.Surjective f)
    (hz : ∀ i, f (X i) = 0) : Function.Surjective (f.comp s.toAlgHom) := by
  let R := (f.comp s.toAlgHom).range
  have le : ⊤ ≤ R.comap f := by
    rw [← gen]
    apply Algebra.adjoin_le
    rintro _ (⟨g,rfl⟩|⟨i,rfl⟩)
    · exact ⟨MonoidAlgebra.of k Γ g,rfl⟩
    · change f (X i) ∈ R
      rw [hz]; exact R.zero_mem
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact le (show x ∈ (⊤ : Subalgebra k B) from trivial)

include gen sk in
theorem bialgebra (r : B →ₐ[k] (T)) (h : ∀ x, r (s x) = x) (z : ∀ i, r (X i) = 0) :
    ∃ t : B →ₐc[k] (T), ∀ x, t (s x) = x := by
  refine ⟨BialgHom.ofAlgHom r ?_ ?_,h⟩
  · apply AlgHom.ext_of_adjoin_eq_top gen
    rintro x (⟨g,rfl⟩|⟨i,rfl⟩)
    · change counit (R := k) (r (s _)) = counit (R := k) (s _)
      rw [h,CoalgHomClass.counit_comp_apply s]
    · obtain ⟨_,_,e⟩ := sk i
      change counit (R := k) (r (X i)) = counit (R := k) (X i)
      rw [z,map_zero,e.counit_eq_zero]
  · apply AlgHom.ext_of_adjoin_eq_top gen
    rintro x (⟨g,rfl⟩|⟨i,rfl⟩)
    · let a := MonoidAlgebra.of k Γ g
      have w : IsGroupLikeElem k a := MonoidAlgebra.isGroupLikeElem_of ..
      change Algebra.TensorProduct.map r r (comul (R := k) (s a)) = comul (R := k) (r (s a))
      rw [(w.map s).comul_eq_tmul_self,Algebra.TensorProduct.map_tmul,h,w.comul_eq_tmul_self]
    · obtain ⟨_,_,e⟩ := sk i
      change Algebra.TensorProduct.map r r (comul (R := k) (X i)) = comul (R := k) (r (X i))
      rw [e.comul_eq_tmul_add_tmul,map_add,Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul,z,TensorProduct.tmul_zero,TensorProduct.zero_tmul,
        add_zero,map_zero]

include gen sk in
theorem split [Finite Γ] (f : B →ₐ[k] (Γ → k)) (hf : Function.Surjective f)
    (hz : ∀ i, f (X i) = 0) : ∃ t : B →ₐc[k] (T), ∀ x, t (s x) = x := by
  let := Fintype.ofFinite Γ
  let g := f.comp s.toAlgHom
  have sur : Function.Surjective g := toral_surj s X gen f hf hz
  have dim : finrank k (T) = finrank k (Γ → k) := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis Γ k),finrank_pi]
  have inj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g.toLinearMap) dim).mpr sur
  let e := AlgEquiv.ofBijective g ⟨inj,sur⟩
  apply bialgebra s X gen sk (e.symm.toAlgHom.comp f)
  · exact fun x => e.symm_apply_apply x
  · intro i; rw [AlgHom.comp_apply,hz,map_zero]

end CatLib.ToralRetraction
