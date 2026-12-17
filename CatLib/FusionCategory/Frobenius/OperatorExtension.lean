/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:31:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralCharacter
public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import CatLib.NumberTheory.IntegralPowerSums
public import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # The integral character criterion without semisimplicity

For an extension the off-diagonal block is a cocycle. Its values are
spanned by the off-diagonal blocks at the generators multiplied on
either side by the diagonal actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical Pointwise MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
local notation "M" => End ℂ V

private theorem fg_block {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W)
    (i : W →ₗ[ℂ] V) (p : V →ₗ[ℂ] W) (h : (Submodule.span ℤ (Set.range σ)).FG) :
    (Submodule.span ℤ (Set.range fun g => i ∘ₗ σ g ∘ₗ p)).FG := by
  let f : End ℂ W →ₗ[ℂ] M :=
    { toFun := fun X => i ∘ₗ X ∘ₗ p
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have a := h.map (f.restrictScalars ℤ)
  rw [Submodule.map_span,← Set.range_comp] at a
  exact a

variable [Group.FG G]

theorem fg_extension (E : M) (invar : ∀ g, E * ρ g * E = ρ g * E)
    (left : (Submodule.span ℤ (Set.range fun g => ρ g * E)).FG)
    (right : (Submodule.span ℤ (Set.range fun g => (1-E) * ρ g)).FG) :
    (Submodule.span ℤ (Set.range ρ)).FG := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let L := Submodule.span ℤ (Set.range fun g => ρ g * E)
  let R := Submodule.span ℤ (Set.range fun g => (1-E) * ρ g)
  let T := Submodule.span ℤ (ρ '' S)
  let D (g : G) := E * ρ g - ρ g * E
  have l (g : G) : ρ g * E ∈ L := Submodule.subset_span (Set.mem_range_self _)
  have r (g : G) : (1-E) * ρ g ∈ R := Submodule.subset_span (Set.mem_range_self _)
  have aux (g : G) (a b : G) : ρ a * D g * ρ b ∈ L * T * R := by
    have hg : g ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top g
    induction hg using Submonoid.closure_induction_left generalizing a b with
    | one => simp [D]
    | mul_left x hx y _ ih =>
      have dx : D x = E * ρ x * (1-E) := by rw [mul_sub,mul_one,invar]
      have coc : D (x*y) = D x * ρ y + ρ x * D y := by
        unfold D
        rw [map_mul,mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc,sub_add_sub_cancel]
      rw [coc,mul_add,add_mul,← mul_assoc (ρ a) (ρ x),← map_mul,
        ← mul_assoc (ρ a) (D x),mul_assoc (ρ a * D x),← map_mul]
      refine Submodule.add_mem _ ?_ (ih (a*x) b)
      rw [dx]
      simpa only [mul_assoc] using Submodule.mul_mem_mul
        (Submodule.mul_mem_mul (l a) (show ρ x ∈ T from Submodule.subset_span ⟨x,hx,rfl⟩)) (r (y*b))
  apply ((left.sup right).sup ((left.mul (Submodule.fg_span (fin.image ρ))).mul right)).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have h : D g ∈ L * T * R := by simpa using aux g 1 1
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,l g,_,r g,rfl⟩,_,h,
    by unfold D; rw [sub_mul,one_mul]; abel⟩

variable [FiniteDimensional ℂ V]

omit [Group.FG G] in
theorem IntegralCharacter.sub (h : IntegralCharacter ρ) (U : Subrepresentation ρ) :
    IntegralCharacter U.toRepresentation := by
  intro g
  suffices ∀ z, End.HasEigenvalue (U.toRepresentation g) z → IsIntegral ℤ z by
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ this 1
  intro z hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  apply isIntegral_eigenvalue_of_integral_traces (ρ g)
    (fun n _ => by rw [← map_pow]; exact h (g^n))
  exact End.hasEigenvalue_of_hasEigenvector (x := v.val)
    ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun e => hv.2 (Subtype.ext e)⟩

private theorem quotient_step (U : Subrepresentation ρ)
    (h : IntegralCharacter ρ)
    (left : (Submodule.span ℤ (Set.range U.toRepresentation)).FG)
    (right : IntegralCharacter U.quotient → (Submodule.span ℤ (Set.range U.quotient)).FG) :
    (Submodule.span ℤ (Set.range ρ)).FG := by
  let π := U.toSubmodule.mkQ
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.toSubmodule.mkQ_surjective)
  have sec (x) : π (s x) = x := LinearMap.congr_fun hs x
  let E : M := 1 - s ∘ₗ π
  have mem (v : V) : E v ∈ U.toSubmodule := by
    rw [← U.toSubmodule.ker_mkQ,LinearMap.mem_ker]
    change π (v - s (π v)) = 0
    rw [map_sub,sec,sub_self]
  let p := E.codRestrict U.toSubmodule mem
  have fix (v : V) (hv : v ∈ U.toSubmodule) : E v = v := by
    have z : π v = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hv)
    change v - s (π v) = v
    rw [z,map_zero,sub_zero]
  have l (g) : ρ g * E = U.toSubmodule.subtype ∘ₗ U.toRepresentation g ∘ₗ p := rfl
  have r (g) : (1-E) * ρ g = s ∘ₗ U.quotient g ∘ₗ π := by
    unfold E
    rw [sub_sub_cancel]
    rfl
  apply fg_extension ρ E
  · intro g
    ext v
    exact fix _ (U.apply_mem_toSubmodule g (mem v))
  · simp_rw [l]
    exact fg_block _ _ _ left
  simp_rw [r]
  apply fg_block _ _ _ (right ?_)
  intro g
  have t := h g
  have a : ρ g = ρ g * E + (ρ g * (1-E)) := by rw [← mul_add,add_sub_cancel,mul_one]
  rw [a,map_add,LinearMap.trace_mul_comm ℂ (ρ g) (1-E),l,r,LinearMap.trace_comp_comm',
    LinearMap.trace_comp_comm' _ s] at t
  have idp : p ∘ₗ U.toSubmodule.subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (fix x x.property)
  rw [LinearMap.comp_assoc,LinearMap.comp_assoc,idp,hs,LinearMap.comp_id,LinearMap.comp_id] at t
  simpa using t.sub (IntegralCharacter.sub ρ h U g)

/-- An integral character controls the full operator span, including every
extension between composition factors. -/
theorem fg_operators (h : IntegralCharacter ρ) :
    (Submodule.span ℤ (Set.range ρ)).FG := by
  induction dim : finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    have art : IsArtinian ℂ[G] ρ.asModule := isArtinian_of_tower ℂ inferInstance
    rcases eq_bot_or_exists_atom_le (⊤ : Submodule ℂ[G] ρ.asModule) with z|⟨P,hP,_⟩
    · have : Subsingleton ρ.asModule := ⟨fun x y =>
        sub_eq_zero.mp ((Submodule.mem_bot ℂ[G]).mp (show x-y ∈ (⊥ : Submodule ℂ[G] ρ.asModule)
          by rw [← z]; trivial))⟩
      have : Subsingleton V := ρ.asModuleEquiv.surjective.subsingleton
      exact Submodule.fg_span (Set.toFinite _)
    let e : Subrepresentation ρ ≃o Submodule ℂ[G] ρ.asModule :=
      Subrepresentation.subrepresentationSubmoduleOrderIso
    let U := e.symm P
    have hu : IsAtom U := (e.symm.isAtom_iff _).mpr hP
    have := irreducible_of_atom hu
    have pos : finrank ℂ U.toSubmodule ≠ 0 := by
      intro zero
      have b := Submodule.finrank_eq_zero.mp zero
      exact hu.1 (bot_unique fun x hx => show x ∈ (⊥ : Submodule ℂ V) from
        b ▸ (show x ∈ U.toSubmodule from hx))
    have lt : finrank ℂ (V ⧸ U.toSubmodule) < n := by
      have := U.toSubmodule.finrank_quotient_add_finrank
      omega
    exact quotient_step ρ U h (fg_complex_operators _ (IntegralCharacter.sub ρ h U))
      (fun t => ih _ lt U.quotient t rfl)

theorem stableSpan_iff_integralCharacter : StableSpan ρ ↔ IntegralCharacter ρ :=
  ⟨StableSpan.character,fun h => exists_invariant_span_of_fg_operator_span ρ
    (Module.finBasis ℂ V) (fg_operators ρ h)⟩

end CatLib.Frobenius.Constituent
