/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:54:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualCusp

/-! # Matching geometric inertia in finite quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}
variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}
variable {b : Fiber V W x l z} {η : Γ l z →* P}

theorem Coord.conjugate [Infinite k] [IsAlgClosed N] [Algebra.IsAlgebraic (Base k x) N]
    (c : Coord x t) (a : constants k U) (b : constants k W)
    (u : U.valuation t < 1) (w : W.valuation t < 1) :
    ∃ g : Γ k x, ∀ v, g v ∈ W ↔ v ∈ U := by
  change ∃ g : Gal(N/fixedField k (pt x)), ∀ v, g v ∈ W ↔ v ∈ U
  have : Algebra.IsAlgebraic (Base k t) N := by rw [Base,← c.field]; infer_instance
  rw [c.field]
  exact cusp_conjugate a b u w

theorem inertia_closed [Algebra.IsAlgebraic (Base k x) N] :
    IsClosed (Axis.stabilizing (Base k x) U : Set (Γ k x)) := by
  have d : IsClosed (decomposition k x U : Set (Γ k x)) :=
    closed_all (r := fun g : Γ k x => fun z => g z ∈ U ↔ z ∈ U) (fun z =>
      closed_orbit (Affine.generic_locally_constant (K := Base k x) z) (fun v => v ∈ U ↔ z ∈ U))
  exact d.inter (closed_all (r := fun g : Γ k x => fun z => z ∈ U →
    U.valuation (g z - z) < 1) (fun z =>
      closed_orbit (Affine.generic_locally_constant (K := Base k x) z) (fun v =>
        z ∈ U → U.valuation (v-z) < 1)))

theorem compact_zero {B I : Type} [TopologicalSpace B] [CompactSpace B] (f : I → B → P)
    (c : ∀ i, Continuous (f i))
    (a : ∀ H : OpenNormalSubgroup P, ∃ b : B, ∀ i, f i b ∈ H) :
    ∃ b : B, ∀ i, f i b = 1 := by
  let D (H : OpenNormalSubgroup P) := {b : B | ∀ i, f i b ∈ H}
  have h (H) : IsClosed (D H) := closed_all (r := fun b i => f i b ∈ H) fun i =>
    H.toOpenSubgroup.isClosed.preimage (c i)
  have d : Directed (· ⊇ ·) D := fun H M =>
    ⟨H ⊓ M,fun b t i => (t i).1,fun b t i => (t i).2⟩
  obtain ⟨H,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := P) isOpen_univ (mem_univ _)
  have : Nonempty (OpenNormalSubgroup P) := ⟨H⟩
  obtain ⟨b,t⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    d a (fun H => (h H).isCompact) h
  exact ⟨b,fun i => all_open fun M => (show b ∈ D M from mem_iInter.mp t M) i⟩

namespace Comparison

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]
variable [IsAlgClosed L] [Algebra.IsAlgebraic (Base l z) L] [Infinite l]
    {A : ValuationSubring L}

theorem inertia_mod (q : Comparison π b η) (a : Model p V W π) (c : Coord x t)
    (h : constants k U) (u : U.valuation t < 1)
    (d : constants l A) (v : A.valuation (c.param b) < 1)
    {g : Γ l z} (j : g ∈ Axis.stabilizing (Base l z) A)
    (s : Stage p N H C m) :
    ∃ (e : P) (w : Γ k x), w ∈ Axis.stabilizing (Base k x) U ∧
      (π w)⁻¹ * (e * η g * e⁻¹) ∈ C := by
  obtain ⟨D⟩ := slice π C
  obtain ⟨y,r⟩ := c.choose a.gauss s.pos
  obtain ⟨R,p,lift,test⟩ := D.at_point c a s b h u y r
  have low : R.valuation (c.param b) < 1 := by
    rw [← c.argument b r,map_pow]
    exact pow_lt_one₀ zero_le lift s.pos.ne'
  obtain ⟨e,me⟩ := (c.point b).conjugate d p v low
  let f := e*g*e⁻¹
  have st : f ∈ Axis.stabilizing (Base _ z) R := conjugate_inertia e me j
  have pow : f (b.red y) ^ m = b.red (y^m) := by
    rw [← map_pow,map_pow b.red,c.argument b r]
    exact (c.point b).fixed f.toRingEquiv (fixes_x f)
  obtain ⟨w,ew,jw⟩ := lift_parameter (y^m) s.pos pow
  have arg : w.val^m = t := (congrArg Subtype.val ew).trans r
  obtain ⟨i,hi,t'⟩ := prescribed_inertia a.tr c h u r arg
  have aa : Acts D.X (D.τ (D.π i)) (RingHom.id V) 1 :=
    ⟨D.i.injective ((D.action_eq i D.X).trans (fixes_x i)),
      fun b => D.i.injective ((D.action_eq i _).trans (fixes_scalar i b.val)),
      one_pos,fun b => (pow_one _).symm⟩
  have zf : AtCusp R 1 f.toRingEquiv := ⟨st.1,fun _ m => by rw [pow_one]; exact st.2 _ m⟩
  have pt := test _ _ _ f.toRingEquiv aa (by
    intro v n
    rw [D.action_eq]
    exact (preserves_small (α := i.toRingEquiv) hi.1 _).mpr n)
    (fun a => by rw [pow_one]; exact fixes_scalar f a) (by
      intro v d e' t
      rw [D.action_eq,e',t'] at t
      exact (congrArg b.red (show d = w from Subtype.ext t.symm)).trans jw) zf
  refine ⟨η e,i,hi,?_⟩
  have k := q.modulo a s D (g := i) (h := f) pt
  rwa [show f = e*g*e⁻¹ from rfl,map_mul,map_mul,map_inv] at k

/-- Inertia at a point of the special line maps into the conjugacy
saturation of the corresponding horizontal inertia group. -/
theorem inertia (q : Comparison π b η) (a : Model p V W π) (c : Coord x t)
    (h : constants k U) (u : U.valuation t < 1)
    (d : constants l A) (v : A.valuation (c.param b) < 1)
    {g : Γ l z} (j : g ∈ Axis.stabilizing (Base l z) A) :
    ∃ (e : P) (w : Γ k x), w ∈ Axis.stabilizing (Base k x) U ∧
      π w = e * η g * e⁻¹ := by
  let I := Axis.stabilizing (Base k x) U
  have : CompactSpace I := isCompact_iff_compactSpace.mp
    (inertia_closed (k := k) (x := x) (U := U)).isCompact
  let f (_ : Unit) (s : P × I) := (π s.2.val)⁻¹ * (s.1 * η g * s.1⁻¹)
  have cf (i : Unit) : Continuous (f i) :=
    (a.continuous.comp (continuous_subtype_val.comp continuous_snd)).inv.mul
      ((continuous_fst.mul continuous_const).mul continuous_fst.inv)
  have tests (H : OpenNormalSubgroup P) : ∃ y, ∀ i, f i y ∈ H := by
    obtain ⟨C,m,s⟩ := a.stage H
    obtain ⟨e,w,r,t⟩ := q.inertia_mod a c h u d v j s
    exact ⟨(e,⟨w,r⟩),fun _ => s.le t⟩
  obtain ⟨y,l⟩ := compact_zero f cf tests
  exact ⟨y.1,y.2.val,y.2.2,inv_mul_eq_one.mp (l ())⟩

end Comparison

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
