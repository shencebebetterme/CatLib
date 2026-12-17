/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:11 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicSplitting.Global

/-! # Splitting scalar factor sets

Unwrap the cohomological splitting theorem in multiplicative notation.
The fixed-point and fixed-field lemmas below are used to recover matrix
coefficients after correcting the semilinear lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicSplitting

open DiscreteModule DiscreteUnits Subgroup IntermediateField

variable {K Γ : Type} [Field K] [NumberField K] [Algebra K Ω]
    [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

include G in

/-- Convert a multiplicatively written factor set to a continuous
two-cocycle, then unwrap its cyclotomic trivialization. -/
theorem trivialize (c : Γ × Γ → Ωˣ) (hc : IsLocallyConstant c)
    (h : ∀ g h k, (c (g*h,k) : Ω) * c (g,h) = c (g,h*k) * (g • (c (h,k) : Ω))) :
    ∃ N : ℕ, ∃ _ : NeZero N, ∃ b : (cycCharMod (Γ := Γ) Ω N).ker → Ωˣ,
      IsLocallyConstant b ∧
      ∀ g h : (cycCharMod (Γ := Γ) Ω N).ker, (c (g,h) : Ω) = (g • (b h : Ω)) / (b (g*h) : Ω) * (b g : Ω) := by
  let a : Z2 (@unitsRep Γ Ω _ _ _) := by
    refine ⟨fun p => Additive.ofMul (c p), (hc.comp Additive.ofMul).continuous, ?_⟩
    intro g s t
    apply DiscreteUnits.ext
    change (c (g*s,t) : Ω) = _
    simp only [toMul_add, toMul_sub, Units.val_mul, Units.val_div_eq_div_val,
      val_unitsRep, toMul_ofMul]
    rw [div_mul_eq_mul_div,← h, mul_div_cancel_right₀ _ (c _).ne_zero]
  obtain ⟨N, nz, zero⟩ := cyclotomic_split (Γ := Γ) ⟦a⟧
  let U := (cycCharMod (Γ := Γ) Ω N).ker
  let r : Z2 (@unitsRep U Ω _ _ _) :=
    ⟨fun p => a.1 (p.1,p.2),
      a.2.1.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)),
      fun g h k => a.2.2 g h k⟩
  have z : ⟦r⟧ = (0 : H2 (@unitsRep U Ω _ _ _)) := zero
  obtain ⟨b,hb,e⟩ := (Submodule.ker_mkQ _).le z
  change ∀ g h : U, Additive.ofMul (c (g,h)) = unitsRep g (b h) - b (g*h) + b g at e
  refine ⟨N,nz,fun g => (b g).toMul,((IsLocallyConstant.iff_continuous _).mpr hb).comp
    Additive.toMul,?_⟩
  intro g h
  have eq := congrArg (fun x : DiscreteUnits Ω => x.toMul.1) (e g h)
  simpa only [toMul_add, toMul_sub, Units.val_mul, Units.val_div_eq_div_val,
    val_unitsRep, toMul_ofMul] using eq

include G in
omit [NumberField K] in
/-- Continuous semilinear descent needs only open stabilizers.
Every vector is fixed by an open subgroup of finite index. -/
theorem span_fixed {V : Type*} [AddCommGroup V] [Module Ω V] (τ : Representation ℤ Γ V)
    (semilin : ∀ g (c : Ω) v, τ g (c • v) = (g • c) • τ g v)
    (lc : ∀ v, IsLocallyConstant (fun g => τ g v)) :
    ⊤ ≤ Submodule.span Ω {v | ∀ g, τ g v = v} := by
  intro v _
  let H : Subgroup Γ :=
    { carrier := {g | τ g v = v}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change τ (g*h) v = v
        rw [map_mul, Module.End.mul_apply,show τ h v = v from hh]
        exact hg
      inv_mem' := by
        intro g hg
        change τ g⁻¹ v = v
        calc
          _ = τ g⁻¹ (τ g v) := by rw [show τ g v = v from hg]
          _ = v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply] }
  have h : H.IsOpen := (lc v).isOpen_fiber v
  have : Finite (Γ ⧸ H) := H.quotient_finite_of_isOpen h
  have : IsClosed (H : Set Γ) := H.isClosed_of_isOpen h
  exact mem_span_fixed (.id _) τ semilin (U := H) (fun _ hv => hv)
    (fixingSubgroup_fixedFieldOf H).le

/-- The field fixed by the modular cyclotomic character is generated
by any primitive root of the corresponding order. -/
theorem cycloField_eq {d : ℕ} [NeZero d] {z : Ω} (hz : IsPrimitiveRoot z d) :
    cycloField d = ℚ⟮z⟯ := by
  have h : cycloGalGroup d = fixingSubgroup Gal(Ω/ℚ) (ℚ⟮z⟯ : Set Ω) := by
    ext g
    erw [mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff]
    simp only [Set.mem_singleton_iff,forall_eq]
    change cycCharMod Ω d g = 1 ↔ g • z = z
    constructor
    · intro e
      have t : (cycCharMod Ω d g).1 = (1 : ℕ) := by simp [e]
      simpa only [pow_one] using (cycCharMod_eq_iff.mp t z hz.pow_eq_one)
    · intro e
      apply Units.ext
      simpa using cycCharMod_eq_of_isPrimitiveRoot (a := 1) hz (e.trans (pow_one _).symm)
  rw [cycloField,h,fixedFieldOf_fixingSubgroup]

end CatLib.CyclotomicSplitting
end
