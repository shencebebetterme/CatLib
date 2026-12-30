/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:01:33 +08:00
-/
module

public import CatLib.FusionRing.TraceConjugacy
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! # Comparing two arithmetic extensions

An irreducible restriction is determined by its trace. When an
intertwiner works also on conjugates of that subgroup, it intertwines
the two extensions up to scalars. Finite determinant leaves only finitely
many possible scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion

open Module Representation
open scoped Pointwise
variable {G A V : Type} [Group G] [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

set_option backward.isDefEq.respectTransparency false

theorem conjugate_of_trace (ρ τ : Representation ℂ G V) (irr : ρ.IsIrreducible)
    (tr : ∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (τ g)) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ g, e.conj (ρ g) = τ g := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hi (U : Submodule ℂ V) (h : ∀ a, ∀ v ∈ U, ρ.asAlgebraHom a v ∈ U) :
      U = ⊥ ∨ U = ⊤ := by
    let P : Subrepresentation ρ := ⟨U,fun g v hv => by
      simpa only [asAlgebraHom_of] using h (MonoidAlgebra.of ℂ G g) v hv⟩
    rcases eq_bot_or_eq_top P with e|e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  have ht (a) : LinearMap.trace ℂ V (ρ.asAlgebraHom a) =
      LinearMap.trace ℂ V (τ.asAlgebraHom a) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simp only [asAlgebraHom_of,tr]
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | smul _ _ h => rw [map_smul,map_smul,map_smul,map_smul,h]
  obtain ⟨e,h⟩ := ActionSpan.equiv_of_trace ρ.asAlgebraHom.toRingHom
    τ.asAlgebraHom.toRingHom hi ht
  refine ⟨e,fun g => LinearMap.ext fun v => ?_⟩
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,asAlgebraHom_of,
    LinearEquiv.apply_symm_apply] using! h (MonoidAlgebra.of ℂ G g) (e.symm v)

variable (s : G →* A) (ρ τ : Representation ℂ A V)

abbrev pull (σ : Representation ℂ A V) (f : G →* A) : Representation ℂ G V := σ.comp f

def determinantFinite (σ : Representation ℂ A V) : Prop :=
  (Set.range fun g => LinearMap.det (σ g)).Finite

theorem scalar_of_restriction (irr : (pull ρ s).IsIrreducible) (e : V ≃ₗ[ℂ] V)
    (he : ∀ g, e.conj (ρ (s g)) = τ (s g)) (a : A)
    (hc : ∀ g, e.conj (ρ (a * s g * a⁻¹)) = τ (a * s g * a⁻¹)) :
    ∃ c : ℂ, τ a = c • e.conj (ρ a) := by
  have inter (g) (v) : e (ρ (s g) v) = τ (s g) (e v) := by
    rw [← he]
    simp
  have conj (g) (v) : e (ρ a (ρ (s g) (ρ a⁻¹ v))) = τ a (τ (s g) (τ a⁻¹ (e v))) := by
    simpa only [map_mul,End.mul_apply,LinearEquiv.conj_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using
      LinearMap.congr_fun (hc g) (e v)
  let X := ρ a⁻¹ * e.symm.conj (τ a)
  let u : IntertwiningMap (pull ρ s) (pull ρ s) := {
    toLinearMap := X
    isIntertwining' := by
      intro g
      apply LinearMap.ext
      intro v
      apply (show Function.Injective (ρ a) from
        Function.LeftInverse.injective (f := ρ a) (g := ρ a⁻¹) (ρ.inv_self_apply a))
      apply e.injective
      change e (ρ a (ρ a⁻¹ (e.symm (τ a (e (ρ (s g) v)) )))) =
        e (ρ a (ρ (s g) (ρ a⁻¹ (e.symm (τ a (e v))))))
      rw [self_inv_apply,LinearEquiv.apply_symm_apply,inter,conj,LinearEquiv.apply_symm_apply,
        inv_self_apply] }
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := pull ρ s) |>.surjective u
  refine ⟨c,LinearMap.ext fun v => ?_⟩
  have h : c • e.symm v = ρ a⁻¹ (e.symm (τ a (e (e.symm v)))) :=
    congrArg (fun t : IntertwiningMap (pull ρ s) (pull ρ s) => t (e.symm v)) hc
  have h' := congrArg (fun x => e (ρ a x)) h.symm
  simpa only [self_inv_apply,LinearEquiv.apply_symm_apply,map_smul] using! h'

theorem finite_scalars [Nontrivial V] (hρ : determinantFinite ρ) (hτ : determinantFinite τ)
    (e : V ≃ₗ[ℂ] V) :
    {c : ℂ | ∃ a, τ a = c • e.conj (ρ a)}.Finite := by
  let D := Set.range (fun a => LinearMap.det (τ a)) * Set.range (fun a => LinearMap.det (ρ a))
  have hd : D.Finite := Set.Finite.mul hτ hρ
  let R (x : ℂ) := {c | c ∈ Polynomial.nthRoots (finrank ℂ V) x}
  refine (hd.biUnion (t := R) (fun x _ => Multiset.finite_toSet _)).subset ?_
  rintro c ⟨a,ha⟩
  let x := LinearMap.det (τ a) * LinearMap.det (ρ a⁻¹)
  refine Set.mem_iUnion₂.mpr ⟨x,⟨_,⟨a,rfl⟩,_,⟨a⁻¹,rfl⟩,rfl⟩,?_⟩
  apply (Polynomial.mem_nthRoots (finrank_pos (R := ℂ) (M := V))).mpr
  have eq : LinearMap.det (e.conj (ρ a)) = LinearMap.det (ρ a) :=
    LinearMap.det_conj (ρ a) e
  unfold x
  rw [ha,LinearMap.det_smul,eq,mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,
    map_one,mul_one]

end CatLib.Frobenius.External.Companion
