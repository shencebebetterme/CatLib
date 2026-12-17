/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:09:37 +08:00
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.ShortComplex.Pushout

/-! # First Ext and splitting of short exact sequences

For the last step of EGNO 4.4.1, we compare splitting of extensions with
vanishing of Mathlib's derived-category Ext. This works in any abelian
category. A roof representing an Ext class is killed by pulling back along
the epimorphism from its degree-zero cycles. Exactness and a pushout then
realize a degree-one class by a short exact sequence.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.Category HomologicalComplex DerivedCategory
set_option backward.isDefEq.respectTransparency false

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cycles of a roof over a single complex give an epimorphism in the
original category, and the cycle inclusion lifts it to the roof. -/
private theorem cycles_epi_lift {X : C} {K : CochainComplex C ℤ}
    (π : K ⟶ (CochainComplex.singleFunctor C 0).obj X) [QuasiIso π] :
    ∃ (p : K.cycles 0 ⟶ X) (_ : Epi p)
      (s : (CochainComplex.singleFunctor C 0).obj (K.cycles 0) ⟶ K),
      (CochainComplex.singleFunctor C 0).map p = s ≫ π := by
  let p := K.homologyπ 0 ≫ homologyMap π 0 ≫ (singleObjHomologySelfIso _ _ _).hom
  refine ⟨p, inferInstance, mkHomFromSingle (K.iCycles 0) (fun j _ => K.iCycles_d 0 j), ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  rw [comp_f, mkHomFromSingle_f, assoc]
  dsimp [p, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  rw [single_map_f_self, homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    ← singleObjCyclesSelfIso_inv_iCycles, assoc, Iso.hom_inv_id_assoc, cyclesMap_i]

private theorem single_effacement [HasDerivedCategory.{w} C] {X : C}
    {L : CochainComplex C ℤ} (φ : Q.obj ((CochainComplex.singleFunctor C 0).obj X) ⟶ Q.obj L)
    (z : IsZero (L.X 0)) :
    ∃ (P : C) (p : P ⟶ X), Epi p ∧ (singleFunctor C 0).map p ≫ φ = 0 := by
  obtain ⟨K, π, h, g, rfl⟩ := right_fac φ
  have : QuasiIso π := by rwa [← isIso_Q_map_iff_quasiIso]
  obtain ⟨p, ep, s, hs⟩ := cycles_epi_lift π
  refine ⟨_, p, ep, ?_⟩
  have zero : s ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    exact z.eq_of_tgt _ _
  change Q.map ((CochainComplex.singleFunctor C 0).map p) ≫ _ = _
  rw [hs, Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, zero, Q.map_zero]

variable [HasExt.{w} C] {X Y : C}

/-- Every positive-degree class is effaced by an epimorphism on the first
argument. There is no need for enough projectives. -/
theorem exists_epi_killing_ext {n : ℕ} (e : Ext X Y (n + 1)) :
    ∃ (P : C) (p : P ⟶ X), Epi p ∧ (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let i := ((singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by lia)).hom.app Y
  let L := (CochainComplex.singleFunctor C (-(n + 1))).obj Y
  obtain ⟨P, p, ep, zero⟩ := single_effacement (X := X) (L := L) (e.hom ≫ i)
    (L.isZero_of_isStrictlyLE (-(n + 1)) 0 (by lia))
  refine ⟨P, p, ep, Ext.homEquiv.injective ?_⟩
  change ((Ext.mk₀ p).comp e (zero_add _)).hom = (0 : Ext P Y (n + 1)).hom
  rw [← cancel_mono i, Ext.zero_hom, Limits.zero_comp, ← Ext.singleFunctor_map_comp_hom, assoc]
  exact zero

/-- Every class in Ext¹(X,Y) is represented by a short exact sequence with
the specified end terms, in Mathlib's convention for the connecting map. -/
theorem exists_shortExact_of_ext_one (e : Ext X Y 1) :
    ∃ (V : C) (i : Y ⟶ V) (p : V ⟶ X) (w : i ≫ p = 0)
      (h : (ShortComplex.mk i p w).ShortExact), h.extClass = e := by
  obtain ⟨P, p, ep, zero⟩ := exists_epi_killing_ext e
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel S.g) }
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS Y e zero (add_zero 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective a
  let F : S ⟶ S.push f :=
    { τ₁ := f
      τ₂ := pushout.inl _ _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [pushout.condition]
      comm₂₃ := by simp }
  refine ⟨_, (S.push f).f, (S.push f).g, (S.push f).zero, hS.push f, ?_⟩
  have eq := hS.extClass_naturality (hS.push f) F
  change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) =
    (Ext.mk₀ (𝟙 _)).comp (hS.push f).extClass (zero_add 1) at eq
  rw [Ext.mk₀_id_comp] at eq
  exact eq.symm.trans ha

/-- A section of the second map kills the connecting class. -/
theorem extClass_eq_zero_of_isSplitEpi {S : ShortComplex C} (h : S.ShortExact)
    [IsSplitEpi S.g] : h.extClass = 0 := by
  have e := congrArg (fun a : Ext S.X₂ S.X₁ 1 =>
    (Ext.mk₀ (section_ S.g)).comp a (zero_add 1)) h.comp_extClass
  simpa only [Ext.mk₀_comp_mk₀_assoc, IsSplitEpi.id, Ext.mk₀_id_comp, Ext.comp_zero] using e

/-- A zero connecting class lifts the identity of the quotient to a section. -/
theorem splitting_of_extClass_eq_zero {S : ShortComplex C} (h : S.ShortExact)
    (hz : h.extClass = 0) : Nonempty S.Splitting := by
  obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ S.X₃ h (Ext.mk₀ (𝟙 _)) (zero_add 1)
    (by rw [Ext.mk₀_id_comp, hz])
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).surjective t
  have hs : s ≫ S.g = 𝟙 _ := (Ext.mk₀_bijective _ _).injective
    (by rw [← Ext.mk₀_comp_mk₀]; exact ht)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ h.exact s hs h.mono_f⟩

/-- Vanishing of Ext¹ follows from splitting all extensions of X by Y. -/
theorem subsingleton_ext_one_of_split (X Y : C)
    (split : ∀ {V : C} (i : Y ⟶ V) (p : V ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → IsSplitEpi p) :
    Subsingleton (Ext.{w} X Y 1) := by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  obtain ⟨V, i, p, w, h, rfl⟩ := exists_shortExact_of_ext_one e
  have := split i p w h
  exact extClass_eq_zero_of_isSplitEpi h

end CatLib
