/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The squared norm of a 1-morphism does not depend on the adjoints chosen to compute it.
-/
public import Canon.Lemmas.Bicategory.Presemisimple.ComponentDim
public import Canon.Lemmas.CategoryTheory.Bicategory.LinearLoop

@[expose] public section
/-! # The squared norm of a 1-morphism is independent of the choices -/

namespace CategoryTheory.Bicategory

open Limits

universe w v u u₁

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
variable (k : Type u₁) [Field k] [∀ a b : C, Linear k (a ⟶ b)]

section EndScalar

variable {a b : C} {g : a ⟶ b}

/-- The scalar of a multiple of a non-zero identity 2-morphism is the multiplier. -/
theorem endScalar_smul_id (hg : 𝟙 g ≠ 0) (c : k) : endScalar k (c • 𝟙 g) = c := by
  have h : 𝟙 g ≠ 0 ∧ ∃ c' : k, c • 𝟙 g = c' • 𝟙 g := ⟨hg, c, rfl⟩
  rw [endScalar, dite_eq_left h]
  exact (smul_left_injective k hg h.2.choose_spec).symm

/-- The scalar of a 2-endomorphism that is not a multiple of the identity is `0`. -/
theorem endScalar_of_forall_ne {φ : g ⟶ g} (h : ∀ c : k, φ ≠ c • 𝟙 g) : endScalar k φ = 0 := by
  rw [endScalar, dite_eq_right]
  rintro ⟨-, c, hc⟩
  exact h c hc

/-- The scalar of any 2-endomorphism of a 1-morphism whose identity is zero is `0`. -/
theorem endScalar_of_id_eq_zero (hg : 𝟙 g = 0) (φ : g ⟶ g) : endScalar k φ = 0 := by
  rw [endScalar, dite_eq_right]
  exact fun h => h.1 hg

/-- The scalar of a multiple of a 2-endomorphism is the multiple of its scalar. -/
theorem endScalar_smul (c : k) (φ : g ⟶ g) : endScalar k (c • φ) = c * endScalar k φ := by
  by_cases hg : 𝟙 g = 0
  · rw [endScalar_of_id_eq_zero k hg, endScalar_of_id_eq_zero k hg, mul_zero]
  by_cases hφ : ∃ d : k, φ = d • 𝟙 g
  · obtain ⟨d, rfl⟩ := hφ
    rw [smul_smul, endScalar_smul_id k hg, endScalar_smul_id k hg]
  · rw [endScalar_of_forall_ne k fun d hd => hφ ⟨d, hd⟩, mul_zero]
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      simpa using endScalar_smul_id k hg 0
    · refine endScalar_of_forall_ne k fun d hd => hφ ⟨c⁻¹ * d, ?_⟩
      rw [← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hc, one_smul]

end EndScalar

section Norm

variable {A B : C} {f f' : A ⟶ B} {g g' : B ⟶ A} {h h' : A ⟶ B}

/-- The product of the two scalars computed from a right adjoint, a right adjoint of it and an
isomorphism does not depend on these choices, and is the same for an isomorphic 1-morphism,
as soon as every endomorphism of the 1-morphism is a scalar multiple of the identity and
whiskering commutes with the scalars. -/
theorem squaredNormWith_eq_of_iso
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f' ⊣ g') (adj₂' : g' ⊣ h') (i' : f' ≅ h')
    (e : f ≅ f') (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNormWith k adj₁' adj₂' i' = squaredNormWith k adj₁ adj₂ i := by
  obtain ⟨c, h₁, h₂⟩ := exists_smul_loops hl hr adj₁ adj₂ i adj₁' adj₂' i' e hf
  rw [squaredNormWith, squaredNormWith, h₁, h₂, endScalar_smul, endScalar_smul]
  ring

/-- The squared norm of a 1-morphism is `d`, when the 1-morphism has a right adjoint with a right
adjoint isomorphic to it and every choice of these gives the product `d` of the two scalars. -/
theorem squaredNorm_eq_of_forall (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) {d : k}
    (hd : ∀ (g' : B ⟶ A) (h' : A ⟶ B) (adj₁' : f ⊣ g') (adj₂' : g' ⊣ h') (i' : f ≅ h'),
      squaredNormWith k adj₁' adj₂' i' = d) : squaredNorm k f = d := by
  have hex : ∃ d : k, (∃ (g : B ⟶ A) (h : A ⟶ B) (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (a : f ≅ h),
      squaredNormWith k adj₁ adj₂ a = d) ∧
      ∀ (g : B ⟶ A) (h : A ⟶ B) (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (a : f ≅ h),
        squaredNormWith k adj₁ adj₂ a = d :=
    ⟨d, ⟨g, h, adj₁, adj₂, i, hd g h adj₁ adj₂ i⟩, hd⟩
  rw [squaredNorm, dite_eq_left hex]
  exact (hex.choose_spec.2 g h adj₁ adj₂ i).symm.trans (hd g h adj₁ adj₂ i)

/-- The squared norm of a 1-morphism is `0` when it has no right adjoint with a right adjoint
isomorphic to it. -/
theorem squaredNorm_eq_zero_of_forall_isEmpty
    (hf : ∀ (g : B ⟶ A) (h : A ⟶ B), (f ⊣ g) → (g ⊣ h) → IsEmpty (f ≅ h)) :
    squaredNorm k f = 0 := by
  rw [squaredNorm, dite_eq_right]
  rintro ⟨d, ⟨g, h, adj₁, adj₂, a, -⟩, -⟩
  exact (hf g h adj₁ adj₂).false a

/-- The squared norm of a 1-morphism whose endomorphisms are the scalars is the product of the
two scalars computed from any right adjoint, any right adjoint of it and any isomorphism. -/
theorem squaredNorm_eq_squaredNormWith
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNorm k f = squaredNormWith k adj₁ adj₂ i :=
  squaredNorm_eq_of_forall k adj₁ adj₂ i fun _ _ adj₁' adj₂' i' =>
    squaredNormWith_eq_of_iso k hl hr adj₁ adj₂ i adj₁' adj₂' i' (Iso.refl f) hf

/-- Isomorphic 1-morphisms whose endomorphisms are the scalars have the same squared norm. -/
theorem squaredNorm_eq_of_iso
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    (e : f ≅ f') (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNorm k f' = squaredNorm k f := by
  have hf' : ∀ φ : f' ⟶ f', ∃ c : k, φ = c • 𝟙 f' := fun φ => by
    obtain ⟨c, hc⟩ := hf (e.hom ≫ φ ≫ e.inv)
    refine ⟨c, ?_⟩
    have := congrArg (fun ψ => e.inv ≫ ψ ≫ e.hom) hc
    simpa using this
  by_cases hd : Nonempty (Σ (g : B ⟶ A) (h : A ⟶ B), (f ⊣ g) × (g ⊣ h) × (f ≅ h))
  · obtain ⟨g, h, adj₁, adj₂, i⟩ := hd
    rw [squaredNorm_eq_squaredNormWith k hl hr adj₁ adj₂ i hf,
      squaredNorm_eq_squaredNormWith k hl hr (adj₁.ofIsoLeft e) adj₂ (e.symm ≪≫ i) hf']
    exact squaredNormWith_eq_of_iso k hl hr adj₁ adj₂ i _ _ _ e hf
  · rw [squaredNorm_eq_zero_of_forall_isEmpty k fun g h adj₁ adj₂ =>
        ⟨fun i => hd ⟨⟨g, h, adj₁.ofIsoLeft e.symm, adj₂, e ≪≫ i⟩⟩⟩,
      squaredNorm_eq_zero_of_forall_isEmpty k fun g h adj₁ adj₂ =>
        ⟨fun i => hd ⟨⟨g, h, adj₁, adj₂, i⟩⟩⟩]

end Norm

section Dimension

/-- The dimension of a category of 1-morphisms whose simple objects are, up to isomorphism and
without repetition, the members of a finite family, each with only scalar endomorphisms: it is
the sum of the squared norms of the members. -/
theorem homDim_eq_sum
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    {A B : C} {ι : Type*} [Fintype ι] (s : ι → (A ⟶ B)) (hs : ∀ i, Simple (s i))
    (hinj : ∀ i j, Nonempty (s i ≅ s j) → i = j)
    (hsurj : ∀ g : A ⟶ B, Simple g → ∃ i, Nonempty (g ≅ s i))
    (hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i)) :
    homDim k A B = ∑ i, squaredNorm k (s i) := by
  have hout : ∀ i, Nonempty ((⟦s i⟧ : Quotient (isIsomorphicSetoid (A ⟶ B))).out ≅ s i) :=
    fun i => Quotient.exact (Quotient.out_eq (⟦s i⟧ : Quotient (isIsomorphicSetoid (A ⟶ B))))
  let E : ι → {x : Quotient (isIsomorphicSetoid (A ⟶ B)) // Simple x.out} := fun i =>
    ⟨⟦s i⟧, have := hs i; Simple.of_iso (hout i).some⟩
  have hE : Function.Bijective E := by
    constructor
    · intro i j hij
      exact hinj i j (Quotient.exact (congrArg Subtype.val hij))
    · rintro ⟨x, hx⟩
      obtain ⟨i, ⟨e⟩⟩ := hsurj x.out hx
      refine ⟨i, Subtype.ext ?_⟩
      change (⟦s i⟧ : Quotient (isIsomorphicSetoid (A ⟶ B))) = x
      rw [← Quotient.out_eq x]
      exact Quotient.sound ⟨e.symm⟩
  rw [homDim, ← finsum_comp_equiv (Equiv.ofBijective E hE), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact squaredNorm_eq_of_iso k hl hr (hout i).some.symm (hsc i)

end Dimension

end CategoryTheory.Bicategory
