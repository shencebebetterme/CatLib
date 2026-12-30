/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:44 +08:00
-/
module

public import CatLib.Models.NearGroupFour.VacuumRoots

/-! # Finite parameter spaces for the two near groups of order four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The cyclic row has two mixed phases. On the Klein row there is no
such extra invariant, and the second coordinate is set to one. -/
def Allowed (s : Shape) (p : ℂ × ℂ) : Prop :=
  p.1 ^ 2 + p.1 = (4:ℂ)⁻¹ ∧
    match s with
    | .klein => p.2 = 1
    | .cyclic => p.2 ^ 2 = -1

def parameter (s : Shape) (σ : ℂ ≃+* ℂ) : ℂ × ℂ :=
  (σ positiveVacuum,match s with
    | .klein => 1
    | .cyclic => σ Complex.I)

variable (s : Shape)

theorem parameter_allowed (σ : ℂ ≃+* ℂ) : Allowed s (parameter s σ) := by
  constructor
  · simpa only [parameter,map_add,map_pow,map_inv₀,map_ofNat] using congrArg σ vacuum_square
  cases s
  · rfl
  · change σ Complex.I ^ 2 = -1
    rw [← map_pow,Complex.I_sq,map_neg,map_one]

theorem exists_parameter (p : ℂ × ℂ) (h : Allowed s p) :
    ∃ σ : ℂ ≃+* ℂ, parameter s σ = p := by
  cases s
  · obtain ⟨σ,e,_⟩ := exists_automorphism h.1 Complex.I_sq
    exact ⟨σ,Prod.ext e (Eq.symm h.2)⟩
  · obtain ⟨σ,e,f⟩ := exists_automorphism (z := p.2) h.1 h.2
    exact ⟨σ,Prod.ext e f⟩

/-- The vacuum bit selects the sign of the square root of two. The
cyclic row also records the sign of the square root of minus one. -/
abbrev Marks : Shape → Type
  | .klein => Bool
  | .cyclic => Bool × Bool

def twoChoices {a b : ℂ} (ne : a ≠ b) (P : ℂ → Prop)
    (h : ∀ x, P x ↔ x = a ∨ x = b) : Bool ≃ {x // P x} := by
  let f : Bool → {x // P x} := fun i =>
    if i then ⟨b,(h b).mpr (.inr rfl)⟩ else ⟨a,(h a).mpr (.inl rfl)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_|_) (_|_) eq <;> simp [f,ne,Ne.symm ne] at eq ⊢
  · rintro ⟨x,hx⟩
    rcases (h x).mp hx with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

def vacua := twoChoices vacuum_distinct _ vacuum_choices

def phases : Bool ≃ {z : ℂ // z ^ 2 = -1} :=
  twoChoices (a := Complex.I) (b := -Complex.I)
    (by intro e; exact Complex.I_ne_zero (by linear_combination e / 2))
    _ (fun z => by rw [← Complex.I_sq,sq_eq_sq_iff_eq_or_eq_neg])

def choices : Marks s ≃ {p // Allowed s p} := by
  cases s
  · refine vacua.trans ⟨fun t => ⟨(t.val,1),t.property,rfl⟩,
      fun p => ⟨p.val.1,p.property.1⟩,fun _ => rfl,fun p => ?_⟩
    exact Subtype.ext (Prod.ext rfl (Eq.symm p.property.2))
  · exact (vacua.prodCongr phases).trans Equiv.subtypeProdEquivProd.symm

theorem marks_card : Nat.card (Marks s) = if s = .klein then 2 else 4 := by
  cases s <;> simp [Marks]

def automorphism (b : Marks s) : ℂ ≃+* ℂ :=
  (exists_parameter s _ (choices s b).property).choose

theorem parameter_choice (b : Marks s) :
    parameter s (automorphism s b) = (choices s b).val :=
  (exists_parameter s _ (choices s b).property).choose_spec

end CatLib.NearGroupFour
