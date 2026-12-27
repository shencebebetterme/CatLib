/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The vector space of a super vector space, with its parity.
-/
public import CatLib.TwoCategory.EmergentFermions.Deligne.SuperFibre
public import CatLib.Models.GradedVec.Scalar.Fibre
public import CatLib.Models.GradedVec.Scalar.SuperLine

@[expose] public section
/-!
# The fibre functor of super vector spaces

Forgetting the degree is a monoidal functor from super vector spaces to vector spaces. It turns
the braiding, corrected by the sign of two odd vectors, into the exchange of tensor factors.

* `CatLib.HigherCategory.EmergentFermions.exists_superVec_fibre`: these facts.
-/

open CategoryTheory MonoidalCategory CatLib.TensorCategory groupCohomology
open scoped TensorProduct

universe v

namespace CatLib.HigherCategory.EmergentFermions

variable (k : Type v) [Field k]

open VecG

/-- The signs of the degrees `a` and `b` determine the sign of the exchange. -/
theorem half_signs [CharZero k] (a b : Multiplicative (ZMod 2)) :
    (2 : k)⁻¹ * (1 + (parityCharacter k a : k) + (parityCharacter k b : k) -
      (parityCharacter k a : k) * (parityCharacter k b : k)) * ((VecG.sVecCocycle k).1.2 a b : k) = 1 := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
  have h1 : parityCharacter k (.ofAdd 1) = -1 := VecG.zsign_one k
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [VecG.sVecCocycle_braid, h1, VecG.zsign_zero, VecG.zsign_one] <;> norm_num

theorem mat_signTwist_parityMap (X Y : superVec k) (i i' : X.ι) (j j' : Y.ι) :
    VecG.mat (signTwist k ((parityMap k).app X) ((parityMap k).app Y)) (i, j) (i', j') =
      if i = i' ∧ j = j' then (2 : k)⁻¹ * (1 + (parityCharacter k (X.deg i) : k) +
        (parityCharacter k (Y.deg j) : k) - (parityCharacter k (X.deg i) : k) * (parityCharacter k (Y.deg j) : k))
      else 0 := by
  rw [signTwist, signPoly, ← MonoidalCategory.tensorHom_def]
  have h1 : VecG.mat (𝟙 (X ⊗ Y)) (i, j) (i', j') = if i = i' ∧ j = j' then 1 else 0 :=
    (Matrix.one_apply).trans (if_congr Prod.mk_inj rfl rfl)
  have h2 := VecG.mat_whiskerRight ((parityMap k).app X) Y (i, j) (i', j')
  have h3 := VecG.mat_whiskerLeft X ((parityMap k).app Y) (i, j) (i', j')
  have h4 := VecG.mat_tensorHom ((parityMap k).app X) ((parityMap k).app Y) (i, j) (i', j')
  rw [mat_parityMap] at h2 h3
  rw [mat_parityMap, mat_parityMap] at h4
  refine (congrArg ((2 : k)⁻¹ * ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2)
    h3) h4)).trans ?_
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

theorem signTwist_parityMap_comp_braiding [CharZero k] (X Y : superVec k) :
    signTwist k ((parityMap k).app X) ((parityMap k).app Y) ≫ (β_ X Y).hom =
      VecG.mono (Equiv.prodComm X.ι Y.ι) (VecG.degPreserving_prodComm X Y) fun _ => 1 := by
  refine VecG.hom_ext ?_
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [VecG.braiding_hom_eq]
  refine (VecG.mat_comp_mono _ _ _ _ _ _).trans ((congrArg (· * _)
    (mat_signTwist_parityMap k X Y i i' j j')).trans (Eq.trans ?_
      (VecG.mat_mono_apply _ _ _ _ _).symm))
  change _ * ((VecG.sVecCocycle k).1.2 (X.deg i') (Y.deg j') : k) =
    if (j, i) = (j', i') then (1 : k) else 0
  by_cases h : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
    exact half_signs k _ _
  · rw [if_neg h, if_neg fun h' => h ⟨(Prod.mk_inj.1 h').2, (Prod.mk_inj.1 h').1⟩, zero_mul]

/-- **The fibre functor of super vector spaces.** -/
theorem exists_superVec_fibre [CharZero k] :
    ∃ (V : (VecG.superVec k) ⥤ ModuleCat.{v} k) (_ : V.Monoidal)
      (π : 𝟭 (VecG.superVec k) ⟶ 𝟭 (VecG.superVec k)), IsSuperFibre k V π ∧
        π.app (VecG.fermionLine k) = -𝟙 _ := by
  let V : superVec k ⥤ ModuleCat.{v} k := VecG.toModuleCat _
  let hV : V.Monoidal := (VecG.toModuleCatCoreMonoidal fun _ _ _ => rfl).toMonoidal
  have h2 : parityMap k ≫ parityMap k = 𝟙 _ :=
    NatTrans.ext (funext fun X => parityMap_comp_self k X)
  suffices h : IsSuperFibre k V (parityMap k) from ⟨V, hV, parityMap k, h, parityMap_odd k⟩
  refine ⟨inferInstanceAs (VecG.toModuleCat _).Additive,
    inferInstanceAs ((VecG.toModuleCat _).Linear k), inferInstanceAs (VecG.toModuleCat _).Faithful,
    fun X => (inferInstance : Module.Finite k (X.ι → k)), inferInstance, h2, fun X Y => ?_⟩
  refine (congrArg (fun t => Functor.LaxMonoidal.μ V X Y ≫ V.map t)
    (signTwist_parityMap_comp_braiding k X Y)).trans ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x : X.ι → k) (y : Y.ι → k)
  funext (q : Y.ι × X.ι)
  refine (VecG.toLinearMapRight'_monomial_apply (Equiv.prodComm X.ι Y.ι) _ _ q).trans ?_
  change VecG.piTensorEquiv X.ι Y.ι (x ⊗ₜ[k] y) (q.2, q.1) * 1 =
    VecG.piTensorEquiv Y.ι X.ι (y ⊗ₜ[k] x) q
  rw [VecG.piTensorEquiv_tmul, VecG.piTensorEquiv_tmul, mul_one, mul_comm]

end CatLib.HigherCategory.EmergentFermions
