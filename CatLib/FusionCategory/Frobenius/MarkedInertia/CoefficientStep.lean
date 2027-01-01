/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:06:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.CoveredDirections

/-! # Acting on the normalized ratio charts by a change of constants
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {x : Fin n → K}
    {ι : Type*} {w : Fin n → ι} {Q R : Type} [Group Q] [Group R]
    {π : group k x (colorPerm w) →* Q} {q : stabilizer w →* Q}
    {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0} {m : ℕ}
    {L : IntermediateField k K} {y : Form n → Kˣ}
    {A : Layer m (units h hn) y L (flags h hn)}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → k} {d : Form n}
    {g a : Gal(K/(fieldOf k (units h hn)))}
    {τ : k ≃+* k} {F : K ≃+* K}

structure CoeffStep (x : Fin n → K) (τ : k ≃+* k) (F : K ≃+* K) : Prop where
  scalar : ∀ b, F (algebraMap k K b) = algebraMap k K (τ b)
  coord : ∀ i, F (x i) = x i

namespace CoeffStep

variable (u : CoeffStep x τ F)
include u

theorem symm : CoeffStep x τ.symm F.symm :=
  ⟨fun b => F.injective (by rw [F.apply_symm_apply,u.scalar,τ.apply_symm_apply]),
    fun j => F.injective (by rw [F.apply_symm_apply,u.coord])⟩

theorem form_fixed (d : Form n) : F (form x d) = form x d := by
  change F.toRingHom (form x d) = _
  rw [form_map,show F.toRingHom ∘ x = x from funext u.coord]

theorem ratio_fixed (d b : Form n) :
    F (units h hn d / units h hn b).val = (units h hn d / units h hn b).val := by
  rw [Units.val_div_eq_div_val,map_div₀]
  exact congrArg₂ HDiv.hDiv (u.form_fixed d) (u.form_fixed b)

theorem base (i : Choice (Form n)) :
    ring k (weight (units h hn)) i ≤ (ring k (weight (units h hn)) i).comap F.toRingHom := by
  rw [ring,affine_eq]
  apply generates
  · intro b
    change F (algebraMap k K b) ∈ baseRing (algebraMap k K) (weight (units h hn)) i
    rw [u.scalar]
    exact base_scalar _ _ _ _
  intro s d m
  change F (units h hn (i s).val / units h hn d).val ∈
    baseRing (algebraMap k K) (weight (units h hn)) i
  rw [u.ratio_fixed]
  exact chart _ _ _ _ _ m

theorem regular (i : Choice (Form n)) :
    charts (weight (units h hn)) (⊤ : IntermediateField k K) i ≤
      (charts (weight (units h hn)) (⊤ : IntermediateField k K) i).comap F.toRingHom := by
  let R := ring k (weight (units h hn)) i
  let b : R →+* R := (F.toRingHom.comp R.subtype).codRestrict _ (fun x => u.base _ x.2)
  exact fun x m => ⟨trivial,IsIntegral.map_of_comp_eq b F.toRingHom rfl m.2⟩

def transfer (i : Choice (Form n)) :
    charts (weight (units h hn)) (⊤ : IntermediateField k K) i →+*
      charts (weight (units h hn)) (⊤ : IntermediateField k K) i :=
  (F.toRingHom.comp (charts _ _ _).subtype).codRestrict _ fun x => u.regular _ x.2

end CoeffStep

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
