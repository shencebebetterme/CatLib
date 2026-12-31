/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:00:43 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ModeSlopes

/-! # The multiplicative filtration of exponential polynomials
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}

  {a b : OrderValue} {A B D : OrderValue → Prop}

def modes (κ : ℂ ≃+* PadicAlgCl ℓ) (A : OrderValue → Prop) : Submodule ℂ Samples :=
  ⨆ z : {z // Near κ z ∧ A (priority κ z)}, shift.maxGenEigenspace z.val

theorem mem_modes (h : Near κ x) (t : A (priority κ x)) (m : u ∈ shift.maxGenEigenspace x) :
    u ∈ modes κ A := Submodule.mem_iSup_of_mem ⟨x,h,t⟩ m

theorem wave_modes (h : Near κ x) (t : A (priority κ x)) (P : ℂ[X]) :
    wave x P ∈ modes κ A := mem_modes h t (wave_mem _ _)

@[elab_as_elim] theorem mode_induction {motive : Samples → Prop} {w : Samples} (h : w ∈ modes κ A)
    (single : ∀ z, Near κ z → A (priority κ z) → ∀ P, motive (wave z P))
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v)) : motive w := by
  refine Submodule.iSup_induction _ (motive := motive) h ?_ zero add
  intro z w hw
  obtain ⟨P,rfl⟩ := wave_of_mem z.property.1.ne hw
  exact single z z.property.1 z.property.2 P

theorem modes_mono (kk : ∀ a, A a → B a) : modes κ A ≤ modes κ B := by
  intro u hu
  exact mode_induction hu (fun _ h t P => wave_modes h (kk _ t) P)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)

theorem modes_mul (kk : ∀ a b, A a → B b → D (a+b))
    (hu : u ∈ modes κ A) (hv : v ∈ modes κ B) : u*v ∈ modes κ D := by
  refine mode_induction (motive := fun w => w*v ∈ modes κ D) hu ?single ?zero ?add
  case zero => rw [zero_mul]; exact Submodule.zero_mem _
  case add => intro _ _ p q; rw [add_mul]; exact Submodule.add_mem _ p q
  case single =>
    intro x h t P
    refine mode_induction (motive := fun w => wave x P * w ∈ modes κ D) hv ?single ?zero ?add
    case zero => rw [mul_zero]; exact Submodule.zero_mem _
    case add => intro _ _ p q; rw [mul_add]; exact Submodule.add_mem _ p q
    case single =>
      intro y k r Q
      rw [wave_mul]
      exact wave_modes (h.mul k) (by rw [h.priority_mul k]; exact kk _ _ t r) _

theorem modes_slope (hu : u ∈ modes κ A) : ∃ v ∈ modes κ A, Slope κ u v := by
  refine mode_induction (motive := fun w => ∃ v ∈ modes κ A, Slope κ w v) hu ?single ?zero ?add
  case zero => exact ⟨0,Submodule.zero_mem _,Slope.zero⟩
  case add =>
    intro _ _ p q
    obtain ⟨v,h,k⟩ := p
    obtain ⟨w,g,j⟩ := q
    exact ⟨v+w,Submodule.add_mem _ h g,k.add j⟩
  case single => intro _ h t P; exact ⟨_,wave_modes h t _,wave_slope h P⟩

theorem slope_mem (hu : u ∈ modes κ A) (s : Slope κ u v) : v ∈ modes κ A := by
  obtain ⟨_,m,t⟩ := modes_slope hu
  rwa [s.unique t]

theorem modes_disjoint (p : ¬A (priority κ x)) :
    Disjoint (shift.maxGenEigenspace x) (modes κ A) := by
  unfold modes
  rw [iSup_subtype]
  exact shift.independent_maxGenEigenspace.disjoint_biSup
    (y := {z | Near κ z ∧ A (priority κ z)}) (fun h => p h.2)

abbrev regular (κ : ℂ ≃+* PadicAlgCl ℓ) := modes κ (fun _ => True)
abbrev positive (κ : ℂ ≃+* PadicAlgCl ℓ) := modes κ (0 < ·)
abbrev below (κ : ℂ ≃+* PadicAlgCl ℓ) (a : OrderValue) := modes κ (· < a)
abbrev upto (κ : ℂ ≃+* PadicAlgCl ℓ) (a : OrderValue) := modes κ (· ≤ a)

theorem const_wave (c : ℂ) : (fun _ : ℕ => c) = wave 1 (C c) := by
  ext1 j
  simp [wave]

theorem const_regular (c : ℂ) : (fun _ : ℕ => c) ∈ regular κ := by
  rw [const_wave]
  exact wave_modes near_one trivial _

theorem one_regular : (1 : Samples) ∈ regular κ := const_regular 1

theorem mul_regular (hu : u ∈ regular κ) (hv : v ∈ regular κ) : u*v ∈ regular κ :=
  modes_mul (fun _ _ _ _ => trivial) hu hv

end CatLib.Frobenius.Growth.Torus
