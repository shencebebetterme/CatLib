/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:48:14 +08:00
-/
module

public import CatLib.Models.SlTwo.TorusFaithfulness
public import CatLib.Models.SlTwo.LocalParameter
public import CatLib.NumberTheory.PrimitiveAutomorphism
public import CatLib.Models.SlTwo.Habiro
public import CatLib.Modular.GroupPresentation

/-! # The torus action at every primitive bracket parameter
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory Matrix FusionCenter CatLib.SlTwo.Bracket
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : ℕ)
attribute [local instance] torusLabels
local notation "r" => RecouplingData.ribbon (data k)
local notation "I" => SimpleClass (SU2 k)

/-- The bracket parameter matching the Casimir ribbon twist. -/
def referenceRoot : ℂˣ := -(Circle.toUnits (Circle.exp (Real.pi / (2 * (k+2 : ℕ)))))

theorem primitive_referenceRoot : IsPrimitiveRoot (referenceRoot k : ℂ) (4*(k+2)) :=
  IsPrimitiveRoot.coe_units_iff.mpr (isPrimitiveRoot_neg_toUnits_exp (by omega))

theorem reference_twist (a : Weight k) :
    twistValue (referenceRoot k) a = twist k a := by
  rw [referenceRoot,twistValue,coe_neg_toUnits_exp]
  push_cast
  let z := Complex.exp (Real.pi * Complex.I / (2 * ((k : ℂ) + 2)))
  have h : (-1 : ℂ)^a.val * z ^ (a.val^2 + 2*a.val) = (-1 : ℂ)^a.val * twist k a :=
    twistValue_casimir k a
  rw [neg_eq_neg_one_mul (Complex.exp _),mul_pow,← mul_assoc,← pow_add]
  rw [show a.val + (a.val ^ 2 + 2*a.val) = a.val * (a.val+1) + 2*a.val by ring,
    pow_add,(Nat.even_mul_succ_self _).neg_one_pow,Even.neg_one_pow (even_two_mul _),
    one_mul,one_mul]
  exact mul_left_cancel₀ (by simp) h

theorem reference_qPhase (n : ℕ) : qPhase k n = (referenceRoot k : ℂ) ^ (2*n) := by
  rw [referenceRoot,coe_neg_toUnits_exp,pow_mul,neg_sq,← pow_mul,
    ← Complex.exp_nat_mul,qPhase]
  congr 1
  push_cast
  field_simp

private theorem eq_sMatrix (σ τ : ℂ ≃ₐ[ℚ] ℂ)
    (h : σ (referenceRoot k) = τ (referenceRoot k)) (i j : I) :
    σ ((r).sMatrix ℂ i j) = τ ((r).sMatrix ℂ i j) := by
  have eq (n : ℕ) : σ (qPhase k n) = τ (qPhase k n) := by
    rw [reference_qPhase, map_pow, h, map_pow]
  have eq' (n : ℕ) : σ (qNumber k n) = τ (qNumber k n) := by
    cases n with
    | zero => simp [qNumber]
    | succ n =>
      apply mul_left_cancel₀ (show σ (qPhase k n) ≠ 0 by
        exact (map_ne_zero σ).mpr (qPhase_ne_zero k n))
      rw [← map_mul,eq n,← map_mul,qPhase_mul_qNumber_succ]
      simp only [map_sum,map_pow,eq 2]
  obtain ⟨a,rfl⟩ := (labels k).surjective i
  obtain ⟨b,rfl⟩ := (labels k).surjective j
  have hs : (r).sMatrix ℂ (labels k a) (labels k b) =
      (qNumber k ((a.val+1)*(b.val+1)) : ℂ) := by
    rw [show (r).sMatrix ℂ (labels k a) (labels k b) = (sMatrix k a b : ℂ)
      from congrFun (congrFun (sMatrix_eq k) a) b,sMatrix_eq_div_sin,qNumber]
    push_cast
    rw [mul_assoc (Real.pi : ℂ)]
  rw [hs,eq']

/-- All complex automorphisms carrying the reference root to the same
parameter give exactly the same projective representation. -/
theorem torusAction_conjugate_eq (σ τ : ℂ ≃ₐ[ℚ] ℂ)
    (h : σ (referenceRoot k) = τ (referenceRoot k)) :
    (ProjGenLinGroup.map σ.toRingEquiv.toRingHom).comp (torusAction k) =
      (ProjGenLinGroup.map τ.toRingEquiv.toRingHom).comp (torusAction k) := by
  apply ModularGroupPresentation.hom_ext
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,torusAction,
      ribbonProjectiveRepresentationOver_S,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
    apply congrArg ProjGenLinGroup.mk
    apply Units.ext
    ext i j
    exact eq_sMatrix k σ τ h i j
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,torusAction,
      ribbonProjectiveRepresentationOver_T,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
    apply congrArg ProjGenLinGroup.mk
    apply Units.ext
    ext i j
    change σ (Matrix.diagonal (fun i : I => (twistScalar ℂ r i)⁻¹) i j) =
      τ (Matrix.diagonal (fun i : I => (twistScalar ℂ r i)⁻¹) i j)
    rw [Matrix.diagonal_apply]
    split
    · obtain ⟨a,rfl⟩ := (labels k).surjective i
      rw [(data k).twistScalar_label,← reference_twist]
      simp only [twistValue,map_inv₀,map_pow,map_mul,map_neg,map_one,h]
    · simp

variable {k} {A : ℂˣ} (hA : IsPrimitiveRoot A (4*(k+2)))

theorem root_automorphism (h : IsPrimitiveRoot A (4*(k+2))) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (referenceRoot k) = A :=
  (primitive_referenceRoot k).exists_aut (IsPrimitiveRoot.coe_units_iff.mpr h)

/-- The Galois conjugate at the given bracket root, using inverse twists. -/
def torusAt (h : IsPrimitiveRoot A (4*(k+2))) : SL(2,ℤ) →* PGL(I,ℂ) :=
  (ProjGenLinGroup.map (root_automorphism h).choose.toRingEquiv.toRingHom).comp (torusAction k)

include hA

theorem torusAt_eq (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : σ (referenceRoot k) = A) :
    torusAt hA = (ProjGenLinGroup.map σ.toRingEquiv.toRingHom).comp (torusAction k) :=
  torusAction_conjugate_eq k _ _ ((root_automorphism hA).choose_spec.trans hs.symm)

theorem torusAt_kernel (g : SL(2,ℤ)) : torusAt hA g = 1 ↔ torusAction k g = 1 := by
  let σ := (root_automorphism hA).choose
  rw [torusAt_eq hA σ (root_automorphism hA).choose_spec,MonoidHom.comp_apply]
  refine ⟨fun h => ?_, fun h => by rw [h,map_one]⟩
  have he := congrArg (ProjGenLinGroup.map σ.symm.toRingEquiv.toRingHom) h
  rw [map_one,← MonoidHom.comp_apply,← ProjGenLinGroup.map_comp,
    show σ.symm.toRingEquiv.toRingHom.comp σ.toRingEquiv.toRingHom = RingHom.id ℂ by
      ext x; exact σ.symm_apply_apply x, ProjGenLinGroup.map_id] at he
  exact he

/-- The translation is represented by the diagonal of inverse bracket twists. -/
theorem torusAt_translation :
    ∃ M : GL I ℂ, torusAt hA ModularGroup.T = ProjGenLinGroup.mk M ∧
      M.val.submatrix (labels k) (labels k) =
        Matrix.diagonal (fun j : Weight k => (twistValue A j)⁻¹) := by
  let σ := (root_automorphism hA).choose
  have hs : σ (referenceRoot k) = A := (root_automorphism hA).choose_spec
  rw [torusAt_eq hA σ hs,MonoidHom.comp_apply,torusAction,
    ribbonProjectiveRepresentationOver_T,ProjGenLinGroup.map_mk]
  refine ⟨_,rfl,?_⟩
  ext i j
  change σ (Matrix.diagonal (fun l : I => (twistScalar ℂ r l)⁻¹) (labels k i) (labels k j)) = _
  rw [Matrix.diagonal_apply,Matrix.diagonal_apply,(labels k).injective.eq_iff]
  split
  · rw [(data k).twistScalar_label,← reference_twist]
    simp only [twistValue,map_inv₀,map_pow,map_mul,map_neg,map_one,hs]
  · simp

omit hA in
/-- Uniform detection at every primitive root of every large enough level. -/
theorem torusAt_eventually {g : SL(2,ℤ)} (hg : g ∉ Subgroup.center SL(2,ℤ)) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ {A : ℂˣ} (h : IsPrimitiveRoot A (4*(k+2))), torusAt h g ≠ 1 := by
  obtain ⟨n,hn⟩ := torusAction_eventually hg
  exact ⟨n,fun k hk _ h => mt (torusAt_kernel h g).mp (hn k hk)⟩

omit hA in
/-- The intersection over an arbitrary infinite set of primitive
bracket parameters is the centre. -/
theorem torusAt_common_kernel {S : Set ℂˣ} (hs : S.Infinite)
    (hr : ∀ A ∈ S, ∃ k : ℕ, IsPrimitiveRoot A (4*(k+2))) (g : SL(2,ℤ)) :
    (∀ A ∈ S, ∀ k : ℕ, ∀ h : IsPrimitiveRoot A (4*(k+2)), torusAt h g = 1) ↔
      g ∈ Subgroup.center SL(2,ℤ) := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_,
    fun hc _ _ k h => (torusAt_kernel h g).mpr (torusAction_center k hc)⟩
  obtain ⟨n,hg⟩ := torusAt_eventually hn
  apply hs
  have hf (k : ℕ) : {A : ℂˣ | IsPrimitiveRoot A (4*(k+2))}.Finite := by
    apply ((primitiveRoots (4*(k+2)) ℂ).finite_toSet.preimage Units.val_injective.injOn).subset
    exact fun A hA => (mem_primitiveRoots (by omega)).mpr (IsPrimitiveRoot.coe_units_iff.mpr hA)
  apply ((Set.finite_Iio n).biUnion (fun k _ => hf k)).subset
  intro A hA
  obtain ⟨k,hk⟩ := hr A hA
  exact Set.mem_iUnion₂.mpr ⟨k, lt_of_not_ge (fun hkn => hg k hkn hk (h A hA k hk)), hk⟩

end CatLib.SlTwo.SU2
