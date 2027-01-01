/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:11:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedPeriod

/-! # Simultaneous arithmetic descent with quasi-unipotent monodromy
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
variable [Group.FG G] [FiniteDimensional ℂ V]
  {π : Representation ℂ G V} [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}

theorem marked_trace_field (hr : 0 < r) (a : QuasiAdmissible S r π) :
    Nonempty (TraceField π) := by
  have := a.irr
  exact traceField_nonempty π (algebraic_character π (fun g m => ⟨r,hr,a.power g m⟩) a.rig)

theorem marked_places (hr : 0 < r) (fin : (quasiFamily V S r).Finite) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (κ : ℂ ≃+* PadicAlgCl p),
      ∀ᶠ q : ℕ in atTop, q.Prime → p.Coprime q ∧
        ∀ χ ∈ quasiFamily V S r, ∃ α : Representation ℂ (completion G) V,
          PlaceContinuous κ.toRingHom α ∧ Avoids κ q α ∧
          QuasiAdmissible S r (pull α (incl G)) ∧ character (pull α (incl G)) = χ := by
  have good : ∀ᶠ p : ℕ in atTop, ∀ χ ∈ quasiFamily V S r,
      ∀ [Fact p.Prime], ∀ (κ : ℂ ≃+* PadicAlgCl p) g, ‖κ (χ g)‖ ≤ 1 := by
    apply (eventually_all_finite fin).mpr
    rintro _ ⟨π,h,rfl⟩
    obtain ⟨F⟩ := marked_trace_field hr h
    filter_upwards [eventually_gt_atTop F.d] with p h inst κ g
    exact norm_away κ.toRingHom (Nat.not_dvd_of_pos_of_lt F.pos h) (F.away g)
  filter_upwards [good] with p hp inst κ
  have go : ∀ᶠ q : ℕ in atTop, ∀ χ ∈ quasiFamily V S r,
      q.Prime → ∃ α : Representation ℂ (completion G) V,
        PlaceContinuous κ.toRingHom α ∧ Avoids κ q α ∧
        QuasiAdmissible S r (pull α (incl G)) ∧ character (pull α (incl G)) = χ := by
    apply (eventually_all_finite fin).mpr
    rintro _ ⟨π,h,rfl⟩
    have := h.irr
    obtain ⟨α,c,e⟩ := extend_bounded κ π (bounded_of_trace π ⟨1,hp _ ⟨π,h,rfl⟩ κ⟩)
    have d : PlaceContinuous κ.toRingHom α := c
    filter_upwards [eventually_avoids d] with q hq prime
    exact ⟨α,d,hq prime,e.symm ▸ h,congrArg character e⟩
  filter_upwards [go,eventually_gt_atTop p] with q h hq prime
  exact ⟨(prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos hq)).symm,fun χ m => h χ m prime⟩

variable [T2Space B] [IsTopologicalGroup B] [CompactSpace B] {s : completion G →* B}

theorem OnCovers.marked_source (fin : (quasiFamily V S r).Finite) (h : OnCovers q s)
    (u : Comparison q s) (cop : p.Coprime q) (act : MarkedAction φ (s.comp (incl G) '' S))
    (A : ArithmeticAction (frobeniusPower φ (markedPeriod V S r)))
    {σ : Representation ℂ (completion G) V} (c : PlaceContinuous κ.toRingHom σ)
    (av : Avoids κ q σ) (a : QuasiAdmissible S r (pull σ (incl G))) :
    ∃ ρ : Representation ℂ A.Total V,
      Source (A.embed.comp (s.comp (incl G))) κ.toRingHom (pull σ (incl G)) ρ := by
  obtain ⟨τ,d,e⟩ := u.descend c (av.primary c)
  have l : pull τ (s.comp (incl G)) = pull σ (incl G) :=
    congrArg (fun z => pull z (incl G)) e
  have g := (h.marked_iff u cop d).mp (l.symm ▸ a : QuasiAdmissible S r (pull τ (s.comp (incl G))))
  obtain ⟨v,dv,int⟩ := special_intertwiner τ
    (pull τ (frobeniusPower φ (markedPeriod V S r)).toMulEquiv.toMonoidHom)
    g.irr (fun x => (g.fixed fin h u cop act x).symm)
  obtain ⟨T,t⟩ := operator_of_continuous g.irr d _ v dv int
  obtain ⟨ρ,c⟩ := arithmetic_of_continuous d g.det t A
  exact ⟨ρ,(congrArg (fun z => pull z (s.comp (incl G))) c.restrict).trans l,c.cont,c.det⟩

end CatLib.Frobenius.External.Companion
