/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:02:48 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Four
public import CatLib.FusionCategory.Grothendieck.ScalarAction
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The Galois permutation on Izumi parameters

The two binary coordinates record the mixed phase and exceptional loop.
Scalar conjugation acts by translation, independently in these two coordinates.
The same calculation applies after equivariantization.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u v

variable (s : Branch)

def coordinate (σ : ℂ ≃+* ℂ) : Bool × Bool :=
  (choices s).symm ⟨parameter s σ,allowed s σ⟩

theorem pair_coordinate (σ : ℂ ≃+* ℂ) : pair s (coordinate s σ) = parameter s σ :=
  congrArg Subtype.val ((choices s).apply_symm_apply ⟨parameter s σ,allowed s σ⟩)

theorem pair_injective : Function.Injective (pair s) :=
  fun _ _ h => (choices s).injective (Subtype.ext h)

theorem coordinate_eq_iff (σ τ : ℂ ≃+* ℂ) :
    coordinate s σ = coordinate s τ ↔ parameter s σ = parameter s τ := by
  rw [← (pair_injective s).eq_iff,pair_coordinate,pair_coordinate]

@[simp] theorem coordinate_automorphism (b : Bool × Bool) :
    coordinate s (automorphism s b) = b :=
  pair_injective s ((pair_coordinate s _).trans (parameter_choice s b))

def translate (a : Bool × Bool) : Equiv.Perm (Bool × Bool) where
  toFun b := (a.1 ^^ b.1,a.2 ^^ b.2)
  invFun b := (a.1 ^^ b.1,a.2 ^^ b.2)
  left_inv b := by simp
  right_inv b := by simp

theorem translate_apply (a b : Bool × Bool) :
    translate a b = (a.1 ^^ b.1,a.2 ^^ b.2) := rfl

theorem translate_eq_iff (a b c : Bool × Bool) : translate a b = c ↔ a = translate b c := by
  revert a b c
  decide +kernel

theorem map_pair (τ : ℂ ≃+* ℂ) (b : Bool × Bool) :
    Prod.map τ τ (pair s b) = pair s (translate (coordinate s τ) b) := by
  have r : τ omega = (pair s (coordinate s τ)).1 := congrArg Prod.fst (pair_coordinate s τ).symm
  have d' : τ (d s) = (pair s (coordinate s τ)).2 := congrArg Prod.snd (pair_coordinate s τ).symm
  apply Prod.ext
  · change τ (if b.1 then -1 - omega else omega) = _
    rw [apply_ite τ,map_sub,map_neg,map_one,r]
    cases h : b.1 <;> cases g : (coordinate s τ).1 <;> simp [pair,translate_apply,h,g]
  · change τ (if b.2 then s.mult - d s else d s) = _
    rw [apply_ite τ,map_sub,map_natCast,d']
    cases h : b.2 <;> cases g : (coordinate s τ).2 <;> simp [pair,translate_apply,h,g]

theorem coordinate_trans (σ τ : ℂ ≃+* ℂ) :
    coordinate s (σ.trans τ) = translate (coordinate s τ) (coordinate s σ) := by
  apply pair_injective s
  rw [pair_coordinate,← map_pair,pair_coordinate]
  rfl


section
variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
    (P : Realization ℂ h)
    (detect : ∀ σ τ : ℂ ≃+* ℂ,
      IsTensorEquivalent ℂ (P.conjugate σ).C (P.conjugate τ).C ↔ parameter s σ = parameter s τ)
    {Q : Realization ℂ h} {R : Realization ℂ h} {b c : Bool × Bool}
    (q : IsTensorEquivalent ℂ (P.conjugate (automorphism s b)).C Q.C)
    (r : IsTensorEquivalent ℂ (P.conjugate (automorphism s c)).C R.C)
include detect q r

/-- Comparing realizations in arbitrary universes only needs the two bits
of the original labels and those of the scalar automorphism. -/
theorem scalar_criterion (σ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ (Q.conjugate σ).C R.C ↔ translate (coordinate s σ) b = c := by
  have a := (Realization.tensorSetoid_iff _ _).mp (P.conjugate_trans (automorphism s b) σ)
  have z := (Realization.tensor_equivalent_conjugate _ _ σ q).symm.trans a
  have d := (detect ((automorphism s b).trans σ) (automorphism s c)).trans
    (coordinate_eq_iff s _ _).symm
  rw [coordinate_trans,coordinate_automorphism,coordinate_automorphism] at d
  exact ⟨fun u => d.mp ((z.symm.trans u).trans r.symm),
    fun v => (z.trans (d.mpr v)).trans r⟩

theorem unique_conjugation :
    ∃! a, IsTensorEquivalent ℂ (Q.conjugate (automorphism s a)).C R.C := by
  simp only [scalar_criterion s P detect q r,coordinate_automorphism,translate_eq_iff]
  exact ⟨_,rfl,fun _ h => h⟩

end

/-- Transport the parameter calculation along a classification by actual
scalar conjugates. The models and the quotient may use different universes. -/
theorem tensor_permutation {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
    (P : Realization ℂ h) (e : Quotient (Realization.tensorSetoid.{u,v} ℂ h) ≃ Bool × Bool)
    (detect : ∀ σ τ : ℂ ≃+* ℂ,
      IsTensorEquivalent ℂ (P.conjugate σ).C (P.conjugate τ).C ↔ parameter s σ = parameter s τ)
    (identify : ∀ Q : Realization.{u,v} ℂ h,
      IsTensorEquivalent ℂ (P.conjugate (automorphism s (e (Quotient.mk _ Q)))).C Q.C)
    (σ : ℂ ≃+* ℂ) (x : Quotient (Realization.tensorSetoid ℂ h)) :
    e (Realization.onTensor σ x) = translate (coordinate s σ) (e x) := by
  obtain ⟨Q⟩ := x
  apply Eq.symm
  apply (scalar_criterion s P detect (identify Q) (identify (Q.conjugate σ)) σ).mp
  exact (Realization.tensorSetoid_iff _ _).mp ((Realization.tensorSetoid ℂ h).refl _)

section
variable {X : Type*} (e : X ≃ Bool × Bool) {A : (ℂ ≃+* ℂ) → Equiv.Perm X}
    (law : ∀ σ x, e (A σ x) = translate (coordinate s σ) (e x))
include law

/-- There is exactly one of the four distinguished embeddings taking
one given tensor class to another. -/
theorem unique_move (x y : X) : ∃! b, A (automorphism s b) x = y := by
  have eq (b : Bool × Bool) :
      A (automorphism s b) x = y ↔ b = translate (e x) (e y) := by
    rw [← e.injective.eq_iff,law,coordinate_automorphism,translate_eq_iff]
  exact ⟨_,(eq _).2 rfl,fun b h => (eq b).1 h⟩

theorem fixes_iff (σ : ℂ ≃+* ℂ) (x : X) :
    A σ x = x ↔ σ omega = omega ∧ σ (d s) = d s := by
  have z : translate (e x) (e x) = coordinate s (RingEquiv.refl ℂ) := by
    apply pair_injective s
    rw [pair_coordinate,translate_apply,Bool.xor_self,Bool.xor_self]
    rfl
  rw [← e.injective.eq_iff,law,translate_eq_iff,z,coordinate_eq_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem image_card : Nat.card (Set.range A) = 4 := by
  let f (b : Bool × Bool) : Set.range A := ⟨A (automorphism s b),_,rfl⟩
  suffices Function.Bijective f from
    (Nat.card_congr (Equiv.ofBijective f this).symm).trans (by simp)
  constructor
  · intro b c h
    have q : A (automorphism s b) = A (automorphism s c) := congrArg Subtype.val h
    let x := e.symm (false,false)
    exact (unique_move s e law x (A (automorphism s c) x)).unique
      (congrArg (fun F : Equiv.Perm X => F x) q) rfl
  · rintro ⟨_,σ,rfl⟩
    refine ⟨coordinate s σ,Subtype.ext ?_⟩
    apply Equiv.ext
    intro x
    apply e.injective
    change e (A (automorphism s _) x) = e (A σ x)
    rw [law,law,coordinate_automorphism]

end
end CatLib.IzumiXu.Galois
