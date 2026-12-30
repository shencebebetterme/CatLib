/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:19:09 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialSimplicity
public import CatLib.Models.TambaraYamagami.Center.Odd
public import CatLib.Models.TambaraYamagami.Lens.CenterData

/-! # Simple central objects of the three Tambara–Yamagami families -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open Label CategoryTheory Bicharacter Lens FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]

def signed (z : ℂ) (b : Bool) := if b then root z else -root z

theorem signed_sq (z : ℂ) (b : Bool) : signed z b ^ 2 = z := by
  cases b <;> simp [signed,root_sq]

theorem signed_ne {z : ℂ} (h : z ≠ 0) (b : Bool) : signed z b ≠ 0 :=
  fun e => h (by rw [← signed_sq z b,e]; simp)

theorem signed_injective {z : ℂ} (h : z ≠ 0) : Function.Injective (signed z) := by
  have nz : root z ≠ 0 := signed_ne h true
  intro b c e
  cases b <;> cases c <;> simp [signed,nz,neg_eq_self] at e ⊢
  exact nz (neg_eq_self.mp e.symm)

def single (a : A) (b : Bool) : EvenData χ where
  S := {a}
  s := id
  closed _ h := h
  invol _ := rfl
  δ x := Units.mk0 _ (signed_ne (inv_ne_zero (χ x x).ne_zero) b)
  sq x _ := Units.ext (by rw [Units.val_mul,Units.val_inv_eq_inv_val]; exact
    (pow_two _).symm.trans (signed_sq _ b))

def pair (a b : A) (h : a ≠ b) : EvenData χ where
  S := {a,b}
  s := Equiv.swap a b
  closed x hx := by
    rcases (show x = a ∨ x = b from hx) with rfl|rfl <;> simp
  invol _ := Equiv.swap_apply_self _ _ _
  δ x := if x = a then 1 else (χ a b)⁻¹
  sq x hx := by
    rcases (show x = a ∨ x = b from hx) with rfl|rfl <;>
      simp [h.symm]
    exact IsSymmetricBicharacter.symm (χ := χ) _ _

def defectData (q : Refinements χ) (b : Bool) : OddData χ τ where
  q := q
  Δ := signed (square χ τ q) b
  sq := signed_sq _ b

abbrev Labels := (A × Bool) ⊕ {p : A × A // p.1 < p.2} ⊕ (Refinements χ × Bool)

def crossing : Labels χ → (rules A).MonomialCrossing ℂ
  | .inl (a,b) => (single χ a b).crossing
  | .inr (.inl p) => (pair χ τ p.val.1 p.val.2 p.property.ne).crossing
  | .inr (.inr (q,b)) => (defectData χ τ q b).crossing

theorem hexagon (l : Labels χ) : (crossing χ τ l).Hexagon (recoupling χ τ) := by
  rcases l with ⟨a,b⟩|p|⟨q,b⟩
  · exact (single χ a b).hexagon τ
  · exact (pair χ τ _ _ p.property.ne).hexagon τ
  · exact (defectData χ τ q b).hexagon

def obj (l : Labels χ) : Center (Category χ τ) := (crossing χ τ l).central _ (hexagon χ τ l)

instance simple (l : Labels χ) : Simple (obj χ τ l) := by
  rcases l with ⟨a,b⟩|⟨⟨a,b⟩,h⟩|⟨q,b⟩
  · apply MonomialCrossing.simple (hexagon χ τ _) (a := grp a) (by
      exact ⟨a,rfl,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    obtain rfl : x = a := hx
    exact ⟨grp 0,grp (x+0),(),by simp,rfl⟩
  · apply MonomialCrossing.simple (hexagon χ τ _) (a := grp a) (by
      exact ⟨a,Or.inl rfl,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    rcases (show x = a ∨ x = b from hx) with rfl|rfl
    · exact ⟨grp 0,grp (x+0),(),by simp,rfl⟩
    · exact ⟨duality,duality,(),by simp,congrArg grp (Equiv.swap_apply_left a x)⟩
  · apply MonomialCrossing.simple (hexagon χ τ _) (a := duality) (by exact rfl)
    intro i hi
    obtain rfl : i = duality := hi
    exact ⟨grp 0,duality,(),by simp,rfl⟩

def label (l : Labels χ) : SimpleClass (Center (Category χ τ)) := SimpleClass.of (obj χ τ l)

end CatLib.TambaraYamagami.Double
