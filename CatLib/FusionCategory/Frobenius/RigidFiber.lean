/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:25:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicIrreducible
public import CatLib.FusionCategory.Frobenius.FiberTower

/-! # Reducing the arithmetic argument to vanishing of continuous H¹

Here geometric irreducibility is already known for both members of a
compatible pair. We only need to transfer vanishing of the first
cohomology of their endomorphisms. There is no condition on reducible
systems or on the multiplicity of the top weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter

variable {G B H V : Type} [Group G] [Group B] [Group H]
  [TopologicalSpace H] [TopologicalSpace B] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {S : Set G} {r q p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {e : B →* H} {D : Set H} {π τ : Representation ℂ H V}

/-- The input to the H¹ comparison. Purity refers to the chosen
embedding at infinity. -/
structure PureSimple (e : B →* H) (D : Set H) (κ : ℂ ≃+* PadicAlgCl p)
    (π : Representation ℂ H V) : Prop where
  cont : PlaceContinuous κ.toRingHom π
  irr : (pull π e).IsIrreducible
  det : determinantFinite π
  pure : ∀ x ∈ D, PureAt π x

/-- Rigidity of the geometric restriction over the indicated place. -/
def RigidOn (e : B →* H) (κ : ℂ ≃+* PadicAlgCl p) (π : Representation ℂ H V) : Prop :=
  ContinuousRigid κ.toRingHom ((pull π e).linHom (pull π e))

variable (V) in
def CarriesRigidity (e : B →* H) (D : Set H) (κ : ℂ ≃+* PadicAlgCl p)
    (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ π τ : Representation ℂ H V, PureSimple e D κ π → PureSimple e D ι τ →
    (∀ x ∈ D, (π x).charpoly = (τ x).charpoly) → RigidOn e κ π → RigidOn e ι τ

variable {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {X : FrobeniusPoints A.Total}

variable (V κ ι) in
/-- Tests for the route using rigidity only. -/
structure RigidTests (A : ArithmeticAction φ) (X : FrobeniusPoints A.Total) : Prop where
  curves : EnoughCurves X.forward p ℓ
  near : ∀ π : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom π →
    π.IsIrreducible → determinantFinite π → NearIdentity ι.toRingHom X.forward π
  irreducible : ∀ π τ : Representation ℂ A.Total V,
    PlaceContinuous κ.toRingHom π → π.IsIrreducible → determinantFinite π →
    PlaceContinuous ι.toRingHom τ →
    (∀ x ∈ X.forward, (π x).charpoly = (τ x).charpoly) → τ.IsIrreducible
  rigidity : CarriesRigidity V A.embed X.forward κ ι

variable (V κ ι) in
/-- Common output of the constructions using surjective curves and
the constructions using a separate curve for each finite quotient. -/
structure RealizedTests (A : ArithmeticAction φ) (X : FrobeniusPoints A.Total) : Prop where
  dense : Dense X.forward
  companion : ∀ ρ : Representation ℂ A.Total V,
    PlaceContinuous κ.toRingHom ρ → ρ.IsIrreducible → determinantFinite ρ →
    (∀ x ∈ X.forward, PureAt ρ x) ∧
    ∃ τ : Representation ℂ A.Total V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
      determinantFinite τ ∧ ∀ x ∈ X.forward, (ρ x).charpoly = (τ x).charpoly
  rigidity : CarriesRigidity V A.embed X.forward κ ι

variable [IsTopologicalGroup B] [T2Space B] [Group.FG G] {s : geometric S r →* B}

theorem RigidTests.realized {i : G →* B} (h : RigidTests V κ ι A X) (d : DenseRange i) :
    RealizedTests V κ ι A X := by
  refine ⟨h.curves.dense,?_,h.rigidity⟩
  intro ρ c ir det
  obtain ⟨τ,t,_,dτ,e⟩ := h.curves.companion d X.powers c ir det (h.near ρ c ir det)
  exact ⟨h.curves.pure d c ir det ι,τ,t,h.irreducible ρ τ c ir det t e,dτ,e⟩

theorem OnCovers.admissible (h : OnCovers q s) (u : Comparison q s) (hq : ℓ.Coprime q)
    (hr : 0 < r) {σ : Representation ℂ B V} (g : Geometric ι.toRingHom σ) :
    Admissible S r (pull σ (s.comp (project S r))) := by
  apply Geometric.admissible (τ := pull σ s) (ι := ι) _ hr
  refine ⟨g.cont.comp u.cont,irreducible_pull_dense g.cont u.onto.denseRange g.irr,
    g.det.pull s,?_⟩
  rw [pull_linHom]
  intro b cb
  obtain ⟨a,ca,e⟩ := h.cocycle u hq g.cont.linHom b cb
  obtain ⟨v,hv⟩ := g.rig a ca
  exact ⟨v,fun x => (hv _).trans (e x)⟩

theorem RealizedTests.matches (h : RealizedTests V κ ι A X) (covers : OnCovers q s)
    (u : Comparison q s) (hq : ℓ.Coprime q) (hr : 0 < r)
    {σ : Representation ℂ G V} (adm : Admissible S r σ)
    {ρ : Representation ℂ A.Total V}
    (src : Source (A.embed.comp (s.comp (project S r))) κ.toRingHom σ ρ) :
    ∃ τ : Representation ℂ A.Total V, Matches (A.embed.comp (s.comp (project S r)))
      X.forward κ.toRingHom ι.toRingHom (family V S r) ρ τ (character σ) := by
  have a : Geometric κ.toRingHom (pull ρ A.embed) :=
    geometric_of_pull (PlaceContinuous.comp src.cont A.continuous_embed) u.dense hr
      (fun g hg => by rw [MonoidHom.comp_apply,project_power S r hg,map_one])
      (src.restrict.symm ▸ adm)
  have ir := irreducible_of_pull A.embed a.irr
  obtain ⟨p,τ,t,it,det,z⟩ := h.companion ρ src.cont ir src.det
  have i := ArithmeticAction.geometric_irreducible h.dense
    (κ := κ.toRingHom) src.cont a.irr t it (fun x hx => character_of_charpoly (z x hx))
  have r' := h.rigidity ρ τ ⟨src.cont,a.irr,src.det,p⟩
    ⟨t,i,det,fun x hx => by unfold PureAt; rw [← z x hx]; exact p x hx⟩ z a.rig
  have b : Geometric ι.toRingHom (pull τ A.embed) :=
    ⟨t.comp A.continuous_embed,i,det.pull _,r'⟩
  have v := covers.admissible u hq hr b
  exact ⟨τ,congrArg character src.restrict,src.cont,t,det,v.irr,⟨_,v,rfl⟩,
    fun x hx => character_of_charpoly (z x hx)⟩

theorem RigidTests.matches (h : RigidTests V κ ι A X) (covers : OnCovers q s)
    (u : Comparison q s) (hq : ℓ.Coprime q) (hr : 0 < r)
    {σ : Representation ℂ G V} (adm : Admissible S r σ)
    {ρ : Representation ℂ A.Total V}
    (src : Source (A.embed.comp (s.comp (project S r))) κ.toRingHom σ ρ) :
    ∃ τ : Representation ℂ A.Total V, Matches (A.embed.comp (s.comp (project S r)))
      X.forward κ.toRingHom ι.toRingHom (family V S r) ρ τ (character σ) := by
  exact (h.realized u.dense).matches covers u hq hr adm src

variable (V ι) in
def RigidInput (S : Set G) (r : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (κ : ℂ ≃+* PadicAlgCl p),
    ∃ᶠ q : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : geometric S r →* B) (φ : B ≃ₜ* B),
      q.Prime ∧ Continuous s ∧ Function.Surjective s ∧ OnCovers q s ∧
      ∀ A : ArithmeticAction (frobeniusPower φ (period V S r)),
        ∃ X : FrobeniusPoints A.Total, RealizedTests V κ ι A X

theorem RigidInput.bound (h : RigidInput V ι S r) (hr : 0 < r)
    {σ : Representation ℂ G V} (adm : Admissible S r σ) :
    ∃ C : ℝ, ∀ g, ‖ι.toRingHom (character σ g)‖ ≤ C := by
  obtain ⟨p,⟨hp,κ,t⟩,good⟩ := (h.and_eventually (eventually_good V S hr)).exists
  obtain ⟨q,⟨B,s,φ,hq,c,surj,covers,test⟩,suit,gt⟩ :=
    (t.and_eventually ((eventually_suitable V κ S hr).and (eventually_gt_atTop ℓ))).exists
  have u : Comparison q s := ⟨hq,c,surj,covers.retains⟩
  have hl : ℓ.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fact.out : ℓ.Prime).pos gt)).symm
  obtain ⟨A⟩ := ArithmeticAction.exists_of_dense _ u.dense (frobeniusPower φ (period V S r))
  obtain ⟨X,f⟩ := test A
  refine bounded (V := V) (κ := κ.toRingHom) (A.normal u.dense) f.dense
    (family_finite V S hr) ?_ ⟨σ,adm,rfl⟩
  rintro _ ⟨π,a,rfl⟩
  obtain ⟨ρ,src⟩ := u.arithmetic hr good (suit hq) φ A a
  exact ⟨ρ,f.matches covers u hl hr a src⟩

end CatLib.Frobenius.External.Companion

namespace CatLib.Frobenius.Sphere
open External External.Companion ColoredBraid Module

/-- The prime-by-prime input with the simple-system rigidity test. -/
def PeriodicRigid : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 4 ≤ finrank ℂ V → Profile.TraceCase ρ →
    ∀ r : ℕ, 0 < r → Admissible (twists (stabilizer w)) r ρ →
    (testWords ρ).Nonempty →
    ∀ F : TraceField ρ, ∀ v ∈ F.primes, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ↑ℓ ∈ v.asIdeal →
      ∀ ι : ℂ ≃+* PadicAlgCl ℓ, Above F v ι.toRingHom →
        RigidInput V ι (twists (stabilizer w)) r

theorem PeriodicRigid.localBounds (h : PeriodicRigid) : PeriodicLocalBounds := by
  intro I n hn w V _ _ _ ρ d test irr det p rig
  have := stabilizer_fg w
  obtain ⟨r,hr,pow⟩ := uniform_twist_period w ρ p
  have adm : Admissible (twists (stabilizer w)) r ρ := ⟨irr,det,pow,rig⟩
  intro F l hl v hv
  obtain ⟨ℓ,hℓ,m⟩ := rational_prime v
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι,t,_⟩ := above_prime F v m
  exact boundedAt_of_norm F t
    ((h hn w ρ d test r hr adm ⟨l,hl⟩ F v hv ℓ m ι t).bound hr adm) l.prod

theorem configuration_of_rigid (h : PeriodicRigid) : ConfigurationIntegrality :=
  configuration_iff_local.mpr h.localBounds

end CatLib.Frobenius.Sphere
