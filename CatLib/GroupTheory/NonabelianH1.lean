/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:22:29 +08:00
-/
module

public import CatLib.GroupTheory.TwistedCohomology
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# First cohomology for a nonabelian coefficient group

EGNO 1.7.2(ii) and 1.7.3. Use the order of factors in the book. The
coefficient group acts on crossed homomorphisms by change of splitting.
For abelian coefficients the resulting set agrees with Mathlib's H¹.
-/

@[expose] public section
noncomputable section

open SemidirectProduct groupCohomology

namespace CatLib.NonabelianH1

universe u v

section
variable {G : Type u} {A : Type v} [Group G] [Group A] (ρ : G →* MulAut A)

/-- A crossed homomorphism, written multiplicatively. -/
@[ext] structure Cocycle where
  val : G → A
  condition : ∀ g h, val (g * h) = val g * ρ g (val h)

variable {ρ}

@[simp] theorem Cocycle.val_one (f : Cocycle ρ) : f.val 1 = 1 := by
  simpa only [mul_one, map_one, MulAut.one_apply, left_eq_mul] using f.condition 1 1

instance : SMul A (Cocycle ρ) where
  smul a f :=
    { val := fun g => a * f.val g * (ρ g a)⁻¹
      condition := fun g h => by
        rw [f.condition, map_mul, MulAut.mul_apply]
        simp [mul_assoc] }

theorem smul_val (a : A) (f : Cocycle ρ) (g : G) :
    (a • f).val g = a * f.val g * (ρ g a)⁻¹ := rfl

instance : MulAction A (Cocycle ρ) where
  one_smul f := by ext g; simp [smul_val]
  mul_smul a b f := by ext g; simp [smul_val, mul_assoc]

variable (ρ)

/-- A section has the form g ↦ (f(g),g). It preserves products exactly when
its first coordinate is a crossed homomorphism. -/
def splittingEquiv : Cocycle ρ ≃ (toGroupExtension ρ).Splitting where
  toFun f :=
    { toFun := fun g => ⟨f.val g, g⟩
      map_one' := by ext <;> simp
      map_mul' := fun g h => by ext <;> simp [f.condition]
      rightInverse_rightHom := fun _ => rfl }
  invFun s :=
    { val := fun g => (s g).left
      condition := fun g h => by rw [map_mul, mul_left, right_splitting] }
  left_inv _ := rfl
  right_inv s := by
    apply DFunLike.ext
    intro g
    exact SemidirectProduct.ext rfl (right_splitting s g).symm

theorem splittingEquiv_smul (a : A) (f : Cocycle ρ) (g : G) :
    splittingEquiv ρ (a • f) g =
      inl a * splittingEquiv ρ f g * (inl a)⁻¹ := by
  change (⟨(a • f).val g, g⟩ : A ⋊[ρ] G) = inl a * ⟨f.val g, g⟩ * (inl a)⁻¹
  ext <;> simp [smul_val]

/-- First cohomology as a set of orbits, with no commutativity hypothesis. -/
abbrev Classes := Quotient (MulAction.orbitRel A (Cocycle ρ))

/-- EGNO 1.7.3. The orbit relation corresponds precisely to conjugation by A. -/
def classification : Classes ρ ≃ (toGroupExtension ρ).ConjClasses :=
  Quotient.congr (splittingEquiv ρ) fun f h => by
    change (∃ a : A, a • h = f) ↔ (toGroupExtension ρ).IsConj _ _
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, funext (splittingEquiv_smul ρ a h)⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, (splittingEquiv ρ).injective (DFunLike.ext _ _ fun g => ?_)⟩
      exact (splittingEquiv_smul ρ a h g).trans (congrFun ha g).symm

end

section Abelian

variable {G A : Type u} [Group G] [CommGroup A] (ρ : G →* MulAut A)

/-- The cocycle equation agrees with Mathlib's degree-one differential.
Mathlib places the acted-on term first. -/
def abelianCocycleEquiv : Cocycle ρ ≃ cocycles₁ (twistedCoefficients ρ) where
  toFun f := ⟨fun g => Additive.ofMul (f.val g), (mem_cocycles₁_iff _).mpr fun g h => by
    change f.val (g * h) = ρ g (f.val h) * f.val g
    rw [f.condition, mul_comm]⟩
  invFun f :=
    { val := fun g => Additive.toMul (f g)
      condition := fun g h => by
        rw [mul_comm]
        exact (mem_cocycles₁_iff _).mp f.property g h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pass from multiplicative cocycles to classes in the inhomogeneous complex. -/
def abelianClass (f : Cocycle ρ) : H1 (twistedCoefficients ρ) :=
  H1π _ (abelianCocycleEquiv ρ f)

theorem abelianClass_eq_iff (f h : Cocycle ρ) :
    abelianClass ρ f = abelianClass ρ h ↔ ∃ a : A, a • h = f := by
  rw [abelianClass, abelianClass, H1π_eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    let b : A := Additive.toMul x
    refine ⟨b⁻¹, ?_⟩
    ext g
    have e := congrFun hx g
    change ρ g b / b = f.val g / h.val g at e
    rw [smul_val, map_inv, inv_inv, div_eq_iff_eq_mul.mp e.symm]
    simp only [div_eq_mul_inv]
    ac_rfl
  · rintro ⟨a, rfl⟩
    refine ⟨(show Additive A from Additive.ofMul (a⁻¹)), funext fun g => ?_⟩
    change ρ g a⁻¹ / a⁻¹ = (a • h).val g / h.val g
    symm
    rw [smul_val, div_eq_iff_eq_mul, map_inv, div_eq_mul_inv, inv_inv]
    ac_rfl

theorem abelianClass_surjective : Function.Surjective (abelianClass ρ) := by
  intro x
  induction x using H1_induction_on with
  | _ f =>
    obtain ⟨h, rfl⟩ := (abelianCocycleEquiv ρ).surjective f
    exact ⟨h, rfl⟩

/-- For an abelian coefficient group the two definitions of first cohomology agree. -/
def abelianEquiv : Classes ρ ≃ H1 (twistedCoefficients ρ) :=
  (Quotient.congr (Equiv.refl (Cocycle ρ)) (fun f h => (abelianClass_eq_iff ρ f h).symm)).trans
    (Setoid.quotientKerEquivOfSurjective _ (abelianClass_surjective ρ))

/-- EGNO 1.7.2(ii). Ordinary H¹ classifies splittings up to A-conjugation. -/
def abelianClassification :
    H1 (twistedCoefficients ρ) ≃ (toGroupExtension ρ).ConjClasses :=
  (abelianEquiv ρ).symm.trans (classification ρ)

end Abelian
end CatLib.NonabelianH1
