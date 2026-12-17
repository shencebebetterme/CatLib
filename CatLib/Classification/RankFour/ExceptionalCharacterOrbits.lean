/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:02:02 +08:00
-/
module

public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.NumberTheory.FixedIntegers

/-! # The two quadratic character orbits in the exceptional case -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Exceptional
open scoped Classical

variable {A : Type*} [Ring A]
abbrev G := ℂ ≃ₐ[ℚ] ℂ

/-- Galois transport of a complex character. -/
def act (σ : G) (χ : A →+* ℂ) : A →+* ℂ := σ.toRingEquiv.toRingHom.comp χ

@[simp] theorem act_apply (σ : G) (χ : A →+* ℂ) (a : A) : act σ χ a=σ (χ a) := rfl
@[simp] theorem act_id (χ : A →+* ℂ) : act (AlgEquiv.refl : G) χ=χ := rfl
theorem act_comp (σ τ : G) (χ : A →+* ℂ) : act (σ.trans τ) χ = act τ (act σ χ) := rfl
theorem act_inj (σ : G) : Function.Injective (act (A:=A) σ) :=
  fun _ _ h => RingHom.ext (fun a => σ.injective (DFunLike.congr_fun h a))

private theorem perm_pair {X : Type*} (f : X → X) (inj : Function.Injective f) {a b : X}
    (ab : a≠b) (h : f a=a ∨ f a=b) (k : f b=a ∨ f b=b) :
    (f a=a ∧ f b=b) ∨ (f a=b ∧ f b=a) := by
  rcases h with h|h <;> rcases k with k|k <;> first
  | exact (ab (inj (h.trans k.symm))).elim
  | exact Or.inl ⟨h,k⟩
  | exact Or.inr ⟨h,k⟩

/-- Once the positive and spherical characters lie in different orbits,
an automorphism moving the positive codegree moves both characters. They
therefore exhaust all four rows in two pairs. The stabilizer condition
forces the two permutations to coincide for every automorphism. -/
theorem paired_orbits (F S : A →+* ℂ) (τ : G)
    (full : ∀ χ : Fin 4 → A →+* ℂ, Function.Injective χ → Function.Surjective χ)
    (move : act τ F≠F) (moveS : act τ S≠S)
    (disjoint : ∀ σ ρ : G, act σ F≠act ρ S)
    (fix : ∀ σ : G, act σ S=S → act σ F≠act τ F) :
    let v := ![F,act τ F,S,act τ S]
    Function.Injective v ∧ ∀ σ : G,
      (act σ F=F ∧ act σ (act τ F)=act τ F ∧ act σ S=S ∧ act σ (act τ S)=act τ S) ∨
      (act σ F=act τ F ∧ act σ (act τ F)=F ∧ act σ S=act τ S ∧ act σ (act τ S)=S) := by
  intro v
  let id : G := AlgEquiv.refl
  have fs : F≠S := disjoint id id
  have fs' : F≠act τ S := disjoint id τ
  have f's : act τ F≠S := disjoint τ id
  have f's' : act τ F≠act τ S := disjoint τ τ
  have inj : Function.Injective v := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp_all [v,Matrix.cons_val,Ne.symm move,Ne.symm moveS,Ne.symm fs,Ne.symm fs',Ne.symm f's,Ne.symm f's']
  refine ⟨inj,fun σ => ?_⟩
  have Fset (ρ : G) : act ρ F=F ∨ act ρ F=act τ F := by
    obtain ⟨i,eq⟩ := full v inj (act ρ F)
    fin_cases i
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm
    · exact (disjoint ρ id eq.symm).elim
    · exact (disjoint ρ τ eq.symm).elim
  have Sset (ρ : G) : act ρ S=S ∨ act ρ S=act τ S := by
    obtain ⟨i,eq⟩ := full v inj (act ρ S)
    fin_cases i
    · exact (disjoint id ρ eq).elim
    · exact (disjoint τ ρ eq).elim
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm
  have ff := perm_pair (act σ) (act_inj σ) move.symm (Fset σ) (Fset (τ.trans σ))
  have ss := perm_pair (act σ) (act_inj σ) moveS.symm (Sset σ) (Sset (τ.trans σ))
  rcases ff with f|f <;> rcases ss with s|s
  · exact Or.inl ⟨f.1,f.2,s.1,s.2⟩
  · exact (fix (τ.trans σ) s.2 f.2).elim
  · exact (fix σ s.1 f.1).elim
  · exact Or.inr ⟨f.1,f.2,s.1,s.2⟩

/-- An integral quantity in a Galois pair has integral trace and norm.
The two values can coincide. -/
theorem integral_pair {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (orbit : ∀ σ : G, (σ x=x ∧ σ y=y) ∨ (σ x=y ∧ σ y=x)) :
    (∃ t : ℤ,(t:ℂ)=x+y) ∧ ∃ n : ℤ,(n:ℂ)=x*y := by
  constructor
  · apply integer_of_fixed_complex (hx.add hy)
    intro σ
    rcases orbit σ with h|h <;> simp [h.1,h.2,add_comm]
  · apply integer_of_fixed_complex (hx.mul hy)
    intro σ
    rcases orbit σ with h|h <;> simp [h.1,h.2,mul_comm]

end CatLib.RankFour.Exceptional
