/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Seminormal.Character
public import CatLib.BraidGroup.Hecke.Seminormal.Polytabloid
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section
/-! # Labelling specialized simple Hecke modules by their classical Specht characters

The generic module lives over the rational function field. Its character
on each generator word is an integral Laurent polynomial, specializing
to the classical polytabloid character at one and to the desired module
at the chosen parameter.
-/

noncomputable section
namespace CatLib.HeckeAlgebra
open Seminormal CategoryTheory Hopf AdjacentRelations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {n : ℕ} {k : Type*} [Field k]

/-- A Laurent polynomial with integer coefficients is determined by its value at the
indeterminate of `ℚ(X)`. -/
theorem eval₂_ratFuncX_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨j, f', hf'⟩ := f.exists_T_pow
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) hf'
  rw [map_mul, hf, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f'.map (Int.castRingHom ℚ)) = 0 := by
    rw [← h, Polynomial.map, Polynomial.hom_eval₂]
    refine congrArg₂ (Polynomial.eval₂ · · f') (RingHom.ext_int _ _) ?_
    rw [RatFunc.algebraMap_X]
    rfl
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h'
  rw [h', map_zero] at hf'
  exact (LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hf'.symm

/-- Isomorphic representations have the same traces. -/
theorem _root_.Hopf.FDRep.trace_eq_of_iso {k A : Type*} [Field k] [Ring A] [Algebra k A] {S S' : Hopf.FDRep k A}
    (e : S ≅ S') (a : A) :
    LinearMap.trace k S.V (S.ρ a) = LinearMap.trace k S'.V (S'.ρ a) := by
  have h1 : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id :=
    (Hopf.FDRep.comp_val _ _).symm.trans (congrArg Subtype.val e.hom_inv_id)
  calc LinearMap.trace k S.V (S.ρ a)
      = LinearMap.trace k S.V ((e.inv.1 ∘ₗ e.hom.1) ∘ₗ S.ρ a) := by rw [h1, LinearMap.id_comp]
    _ = LinearMap.trace k S.V (e.inv.1 ∘ₗ (S'.ρ a ∘ₗ e.hom.1)) := by
        rw [LinearMap.comp_assoc, e.hom.2 a]
    _ = LinearMap.trace k S'.V ((S'.ρ a ∘ₗ e.hom.1) ∘ₗ e.inv.1) :=
        LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace k S'.V (S'.ρ a) := by
        have h2 : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id :=
          (Hopf.FDRep.comp_val _ _).symm.trans (congrArg Subtype.val e.inv_hom_id)
        rw [LinearMap.comp_assoc, h2, LinearMap.comp_id]

local notation "X₀" => Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero

theorem isGeneric_ratFuncX_sq : IsGeneric ((X₀ : RatFunc ℚ) * X₀) := by
  let φ := Polynomial.evalRingHom (1 : ℚ)
  have hs : FractionSpecializes φ (RatFunc.X : RatFunc ℚ) 1 := by
    simpa [φ] using FractionSpecializes.of_base (K := RatFunc ℚ) φ Polynomial.X
  exact isGeneric_of_specializes (hs.mul hs)
    (mul_ne_zero RatFunc.X_ne_zero RatFunc.X_ne_zero) (by rw [one_mul]; exact isGeneric_one)

theorem isGeneric_one_sq : IsGeneric (((1 : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ)) := by
  simpa using (isGeneric_one (k := ℚ))

theorem trace_spechtRep_one (μ : YD n) (w : List (Fin (n-1))) :
    LinearMap.trace ℚ _ ((spechtRep (1 : ℚˣ) isGeneric_one_sq μ).ρ (w.map (T _ _)).prod) =
      (μ.1.spechtSubrep ℚ).toRepresentation.character
        ((finCongr μ.2.symm).permCongr (w.map fun i => transposition n i.val).prod) := by
  change LinearMap.trace ℚ (Std μ.1.cells n →₀ ℚ)
    (yrep isGeneric_one_sq μ ((jimboEquiv 1 n).symm (w.map (T _ _)).prod)) = _
  rw [jimboEquiv_symm_prod_T, show (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ w.length = 1 by simp, one_smul]
  exact trace_yrep_eq_character (by simp) isGeneric_one_sq μ.1 μ.2 w

/-- A simple module has the label μ if it is obtained by character
specialization from a generic simple module whose character at one is
the character of the classical Specht module of μ. -/
def IsSpechtSpecialization (q : kˣ) (μ : YD n)
    (S : Hopf.FDRep k (HeckeAlgebra k ((q:k) - ((q⁻¹:kˣ):k)) 1 n)) : Prop :=
  IsIrreducibleRep S.ρ ∧
    ∃ M : Hopf.FDRep (RatFunc ℚ)
        (HeckeAlgebra (RatFunc ℚ) (RatFunc.X - RatFunc.X⁻¹) 1 n),
      IsIrreducibleRep M.ρ ∧
        ∀ w : List (Fin (n-1)), ∃ P : LaurentPolynomial ℤ,
          LinearMap.trace (RatFunc ℚ) M.V (M.ρ (w.map (T _ _)).prod) =
              LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) X₀ P ∧
            LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 P =
              (μ.1.spechtSubrep ℚ).toRepresentation.character
                ((finCongr μ.2.symm).permCongr (w.map fun i => transposition n i.val).prod) ∧
            LinearMap.trace k S.V (S.ρ (w.map (T _ _)).prod) =
              LaurentPolynomial.eval₂ (Int.castRingHom k) q P

variable (q : kˣ) (hq : IsGeneric ((q:k) * q))

/-- The seminormal Specht module has the classical label of the same diagram. -/
theorem isSpechtSpecialization_spechtRep (μ : YD n) :
    IsSpechtSpecialization q μ (spechtRep q hq μ) := by
  refine ⟨spechtRep_irreducible q hq μ, spechtRep X₀ isGeneric_ratFuncX_sq μ,
    spechtRep_irreducible X₀ isGeneric_ratFuncX_sq μ, fun w =>
    ⟨spechtCharacter μ w, trace_spechtRep isGeneric_ratFuncX_sq μ w,
      (trace_spechtRep isGeneric_one_sq μ w).symm.trans (trace_spechtRep_one μ w),
      trace_spechtRep hq μ w⟩⟩

/-- Specialization determines the simple representation up to isomorphism. -/
theorem nonempty_iso_spechtRep {μ : YD n}
    {S : Hopf.FDRep k (HeckeAlgebra k ((q:k) - ((q⁻¹:kˣ):k)) 1 n)}
    (h : IsSpechtSpecialization q μ S) : Nonempty (S ≅ spechtRep q hq μ) := by
  obtain ⟨hS, M, hM, hP⟩ := h
  obtain ⟨ξ, ⟨eM⟩⟩ := exists_iso_spechtRep isGeneric_ratFuncX_sq M hM
  obtain ⟨ν, ⟨eS⟩⟩ := exists_iso_spechtRep hq S hS
  have key (w : List (Fin (n-1))) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 (spechtCharacter ξ w) =
        (μ.1.spechtSubrep ℚ).toRepresentation.character
          ((finCongr μ.2.symm).permCongr (w.map fun i => transposition n i.val).prod) ∧
      LinearMap.trace k S.V (S.ρ (w.map (T _ _)).prod) =
        LaurentPolynomial.eval₂ (Int.castRingHom k) q (spechtCharacter ξ w) := by
    obtain ⟨P, h1, h2⟩ := hP w
    have e : P = spechtCharacter ξ w := eval₂_ratFuncX_injective
      (h1.symm.trans ((Hopf.FDRep.trace_eq_of_iso eM _).trans (trace_spechtRep isGeneric_ratFuncX_sq ξ w)))
    exact e ▸ h2
  have e : ξ = μ := eq_of_trace_spechtRep_eq isGeneric_one_sq fun w =>
    (trace_spechtRep isGeneric_one_sq ξ w).trans ((key w).1.trans (trace_spechtRep_one μ w).symm)
  subst ξ
  have e : ν = μ := eq_of_trace_spechtRep_eq hq fun w =>
    (Hopf.FDRep.trace_eq_of_iso eS _).symm.trans ((key w).2.trans (trace_spechtRep hq μ w).symm)
  subst ν
  exact ⟨eS⟩

end CatLib.HeckeAlgebra
