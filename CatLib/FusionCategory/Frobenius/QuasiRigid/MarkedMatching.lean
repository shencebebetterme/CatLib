/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:12:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedSources
public import CatLib.FusionCategory.Frobenius.RigidFiber

/-! # Comparison of all marked quasi-unipotent characters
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

open Filter
variable [FiniteDimensional ℂ V] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
  [IsTopologicalGroup B] [T2Space B] [CompactSpace B] {s : completion G →* B}
  {A : ArithmeticAction φ} {X : Set A.Total}

variable (V κ ι) in
/-- Companions only need to match on a dense set of arithmetic
Frobenius elements. Parabolic rigidity is a geometric condition. -/
structure MarkedTests (D : Set B) (r : ℕ) (A : ArithmeticAction φ) (X : Set A.Total) : Prop where
  dense : Dense X
  transfer : ∀ ρ : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom ρ →
    determinantFinite ρ → MarkedRigid κ.toRingHom D r (pull ρ A.embed) →
    ∃ τ : Representation ℂ A.Total V, PlaceContinuous ι.toRingHom τ ∧ determinantFinite τ ∧
      MarkedRigid ι.toRingHom D r (pull τ A.embed) ∧
      ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly

variable [Group.FG G]

omit [CompactSpace B] in
theorem MarkedTests.matches (h : MarkedTests V κ ι (s.comp (incl G) '' S) r A X)
    (covers : OnCovers q s) (u : Comparison q s) (hp : p.Coprime q) (hl : ℓ.Coprime q)
    {σ : Representation ℂ G V} (a : QuasiAdmissible S r σ)
    {ρ : Representation ℂ A.Total V}
    (src : Source (A.embed.comp (s.comp (incl G))) κ.toRingHom σ ρ) :
    ∃ τ : Representation ℂ A.Total V, Matches (A.embed.comp (s.comp (incl G)))
      X κ.toRingHom ι.toRingHom (quasiFamily V S r) ρ τ (character σ) := by
  have c : PlaceContinuous κ.toRingHom (pull ρ A.embed) :=
    PlaceContinuous.comp src.cont A.continuous_embed
  have g := (covers.marked_iff (S := S) (r := r) u hp c).mp (src.restrict.symm ▸ a)
  obtain ⟨τ,d,det,t,eq⟩ := h.transfer ρ src.cont src.det g
  have v := (covers.marked_iff u hl t.cont).mpr t
  exact ⟨τ,congrArg character src.restrict,src.cont,d,det,v.irr,⟨_,v,rfl⟩,
    fun x hx => character_of_charpoly (eq x hx)⟩

variable (V) in
def MarkedInput (S : Set G) (r : ℕ) : Prop :=
  ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ),
    ∃ᶠ q : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : completion G →* B)
      (φ : B ≃ₜ* B), Comparison q s ∧ OnCovers q s ∧
      MarkedAction φ (s.comp (incl G) '' S) ∧
      ∀ A : ArithmeticAction (frobeniusPower φ (markedPeriod V S r)),
        ∃ X : Set A.Total, MarkedTests V κ ι (s.comp (incl G) '' S) r A X

theorem MarkedInput.bound (h : MarkedInput V S r) (hr : 0 < r)
    (fin : (quasiFamily V S r).Finite) (ι : ℂ ≃+* PadicAlgCl ℓ) {χ : G → ℂ}
    (m : χ ∈ quasiFamily V S r) :
    ∃ C : ℝ, ∀ g, ‖ι (χ g)‖ ≤ C := by
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  obtain ⟨p,hp,e⟩ := (many.and_eventually (marked_places hr fin)).exists
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ⟩ := padic_iso p
  obtain ⟨q,⟨B,s,φ,u,covers,act,tests⟩,pr,gt⟩ :=
    ((h p ℓ κ ι).and_eventually ((e κ).and (eventually_gt_atTop ℓ))).exists
  obtain ⟨cop,good⟩ := pr u.prime
  have hl : ℓ.Coprime q := (u.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : ℓ.Prime).pos gt)).symm
  obtain ⟨A⟩ := ArithmeticAction.exists_of_dense _ u.full_dense (frobeniusPower φ (markedPeriod V S r))
  obtain ⟨X,t⟩ := tests A
  refine bounded (V := V) (κ := κ.toRingHom) (ι := ι.toRingHom) (A.normal u.full_dense)
    t.dense fin ?_ m
  intro y hy
  obtain ⟨σ,c,av,a,rfl⟩ := good y hy
  obtain ⟨ρ,src⟩ := covers.marked_source fin u cop act A c av a
  exact ⟨ρ,t.matches covers u cop hl a src⟩

end CatLib.Frobenius.External.Companion
