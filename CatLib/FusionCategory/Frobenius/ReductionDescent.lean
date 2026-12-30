/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:57:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializationMap
public import CatLib.FusionCategory.Frobenius.ArithmeticDescent

/-! # Arithmetic descent on a specialized geometric group

Allow any specialization epimorphism preserving the finite quotients
prime to the residue characteristic. There is no lifting hypothesis
on the Frobenius automorphism. The period computed in characteristic
zero still works after specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Filter

variable {G P B V : Type} [Group G] [Group P] [Group B]
  [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
  [TotallyDisconnectedSpace P] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p : ℕ} [Fact p.Prime] {q : ℕ} {κ : ℂ ≃+* PadicAlgCl p}
  {S : Set G} {r : ℕ}

theorem Comparison.pull_geometric {s : P →* B} (h : Comparison q s)
    (hq : p.Coprime q) {τ : Representation ℂ B V}
    (t : Geometric κ.toRingHom τ) (a : Avoids κ q τ) :
    Geometric κ.toRingHom (pull τ s) := by
  refine ⟨t.cont.comp h.cont,irreducible_pull_dense t.cont h.onto.denseRange t.irr,
    t.det.pull s,?_⟩
  rw [pull_linHom]
  apply h.continuousRigid hq t.cont.linHom _ t.rig
  intro x hx
  have e := (a.pull s).primary (t.cont.comp h.cont) x hx
  change τ (s x) = 1 at e
  have inv : τ (s x)⁻¹ = 1 := by
    rw [← one_mul (τ _),← e,← map_mul,mul_inv_cancel,map_one,e]
  apply LinearMap.ext
  intro T
  rw [Representation.linHom_apply,e,inv]
  rfl

variable {s : geometric S r →* B}

omit [IsTopologicalGroup B] [T2Space B] in
theorem Comparison.dense (h : Comparison q s) :
    DenseRange (s.comp (project S r)) :=
  h.onto.denseRange.comp (project_dense S r) h.cont

theorem Comparison.geometric_descent [Group.FG G] (h : Comparison q s) (hr : 0 < r)
    {σ : Representation ℂ (geometric S r) V} (g : Geometric κ.toRingHom σ) (a : Avoids κ q σ) :
    ∃ τ : Representation ℂ B V, Geometric κ.toRingHom τ ∧ Avoids κ q τ ∧ pull τ s = σ := by
  obtain ⟨τ,c,e⟩ := h.descend g.cont (a.primary g.cont)
  have e' : pull τ (s.comp (project S r)) = pull σ (project S r) :=
    congrArg (fun a => pull a (project S r)) e
  refine ⟨τ,geometric_of_pull c h.dense hr ?_ (e'.symm ▸ g.admissible hr),
    avoids_of_pull h.onto (by rw [e]; exact a),e⟩
  intro x hx
  rw [MonoidHom.comp_apply,project_power S r hx,map_one]

theorem Comparison.fixed [Group.FG G] (h : Comparison q s) (hq : p.Coprime q)
    (hr : 0 < r) (φ : B ≃ₜ* B) {τ : Representation ℂ B V}
    (t : Geometric κ.toRingHom τ) (a : Avoids κ q τ) (x : B) :
    character τ (frobeniusPower φ (period V S r) x) = character τ x :=
  fixed_of_translates h.dense hr φ t (fun ψ =>
    (h.pull_geometric hq (t.precomp ψ) (a.pull _)).admissible hr) x

variable [CompactSpace B] [Group.FG G]

theorem Comparison.operator (h : Comparison q s) (hq : p.Coprime q)
    (hr : 0 < r) (φ : B ≃ₜ* B) {τ : Representation ℂ B V}
    (t : Geometric κ.toRingHom τ) (a : Avoids κ q τ) :
    ∃ T, FrobeniusOperator τ κ.toRingHom (frobeniusPower φ (period V S r)) T := by
  obtain ⟨u,d,e⟩ := special_intertwiner τ
    (pull τ (frobeniusPower φ (period V S r)).toMulEquiv.toMonoidHom) t.irr
    (fun x => (h.fixed hq hr φ t a x).symm)
  exact operator_of_intertwiner t _ u d e

variable (V) in
def Suitable (S : Set G) (r : ℕ) (κ : ℂ ≃+* PadicAlgCl p) (q : ℕ) : Prop :=
  p.Coprime q ∧ ∀ σ : Representation ℂ (geometric S r) V,
    Geometric κ.toRingHom σ → Avoids κ q σ

variable (V S κ) in
theorem eventually_suitable (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, q.Prime → Suitable V S r κ q := by
  filter_upwards [eventually_gt_atTop p,eventually_avoids_family V κ S hr] with q gt hq prime
  exact ⟨(prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos gt)).symm,hq prime⟩

theorem Comparison.arithmetic (h : Comparison q s) (hr : 0 < r) (good : GoodPrime V S r p)
    (suit : Suitable V S r κ q) (φ : B ≃ₜ* B)
    (A : ArithmeticAction (frobeniusPower φ (period V S r)))
    {π : Representation ℂ G V} (adm : Admissible S r π) :
    ∃ ρ : Representation ℂ A.Total V,
      Source (A.embed.comp (s.comp (project S r))) κ.toRingHom π ρ := by
  obtain ⟨σ,g,e⟩ := good.geometric hr κ adm
  obtain ⟨τ,t,a,l⟩ := h.geometric_descent hr g (suit.2 σ g)
  obtain ⟨T,hT⟩ := h.operator suit.1 hr φ t a
  obtain ⟨ρ,c⟩ := arithmetic_extension t hT A
  exact ⟨ρ,⟨(congrArg (fun z => pull z (s.comp (project S r))) c.restrict).trans
    ((congrArg (fun z => pull z (project S r)) l).trans e),c.cont,c.det⟩⟩

end CatLib.Frobenius.External.Companion
