/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:10:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedAction

/-! # A uniform field of definition for the marked character family
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module adicCocycles Deformation
variable {G B V : Type} [Group G] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {S : Set G} {D : Set B} {r p q : ℕ}
  {φ : B ≃ₜ* B} {α : Representation ℂ B V}

variable (V) in
def markedPeriod (S : Set G) (r : ℕ) [FiniteDimensional ℂ V] : ℕ :=
  (Nat.card (quasiFamily V S r)).factorial

omit [Group B] [TopologicalSpace B] [Group G] in
theorem fixed_from_finite {C : Set (G → ℂ)} (fin : C.Finite) (f : (B → ℂ) → (B → ℂ))
    (inj : Injective f) (s : G → B) (χ : B → ℂ) (mem : ∀ n, (f^[n] χ) ∘ s ∈ C)
    (sep : ∀ i j, (f^[i] χ) ∘ s = (f^[j] χ) ∘ s → f^[i] χ = f^[j] χ) :
    IsPeriodicPt f (Nat.card C).factorial χ := by
  let := fin.fintype
  let g (i : Fin (Nat.card C + 1)) : C := ⟨_,mem i⟩
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fin,Nat.card_eq_fintype_card]; omega)
  have step (i j : Fin (Nat.card C + 1)) (eq : g i = g j) (lt : i < j) :
      IsPeriodicPt f (Nat.card C).factorial χ := by
    let d := j.val - i.val
    have pos : 0 < d := Nat.sub_pos_of_lt lt
    have le : d ≤ Nat.card C := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.isLt)
    have same := sep i j (congrArg Subtype.val eq)
    have k : i.val+d = j.val := Nat.add_sub_of_le lt.le
    have period : IsPeriodicPt f d χ := by
      apply inj.iterate i
      rw [← iterate_add_apply,k]
      exact same.symm
    obtain ⟨m,hm⟩ := Nat.dvd_factorial pos le
    rw [hm]
    exact period.mul_const m
  exact (lt_or_gt_of_ne ne).elim (step a b e) (step b a e.symm)

variable [FiniteDimensional ℂ V] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}
  [T2Space B] [IsTopologicalGroup B] {s : completion G →* B} [Group.FG G]

theorem MarkedRigid.fixed (fin : (quasiFamily V S r).Finite) (h : OnCovers q s)
    (u : Comparison q s) (cop : p.Coprime q) (act : MarkedAction φ (s.comp (incl G) '' S))
    (g : MarkedRigid κ.toRingHom (s.comp (incl G) '' S) r α) (x : B) :
    character α (frobeniusPower φ (markedPeriod V S r) x) = character α x := by
  let f (χ : B → ℂ) := χ ∘ φ
  have inj : Injective f := fun _ _ e => φ.surjective.injective_comp_right e
  let τ (n) := pull α (frobeniusPower φ n).toMulEquiv.toMonoidHom
  have a (n) : MarkedRigid κ.toRingHom (s.comp (incl G) '' S) r (τ n) :=
    g.precomp (act.power n)
  have idn (n) : f^[n] (character α) = character (τ n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih]; rfl
  have k : IsPeriodicPt f (markedPeriod V S r) (character α) := by
    apply fixed_from_finite fin f inj (s.comp (incl G))
    · intro n
      rw [idn]
      exact ⟨_,(h.marked_iff u cop (a n).cont).mpr (a n),rfl⟩
    intro i j
    rw [idn,idn]
    intro e
    exact funext (fun x => κ.injective (congrFun
      (u.full_dense.equalizer ((a i).cont (LinearMap.trace ℂ V))
        ((a j).cont (LinearMap.trace ℂ V)) (funext fun y => congrArg κ (congrFun e y))) x))
  exact congrFun ((idn _).symm.trans k) x

end CatLib.Frobenius.External.Companion
