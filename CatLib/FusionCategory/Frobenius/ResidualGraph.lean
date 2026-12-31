/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:46:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualLine
public import CatLib.FusionCategory.Frobenius.PerfectDecomposition

/-! # A closed graph for geometric reduction -/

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
variable (b : Fiber V W x l z)

namespace Fiber

def linked (b : Fiber V W x l z) (g : Γ k x) (h : Γ l z) : Prop :=
  g ∈ decomposition k x W ∧ Matches b.r.toRingHom g.toRingEquiv h.toRingEquiv

def graph (b : Fiber V W x l z) : Subgroup (Γ k x × Γ l z) where
  carrier := {p | b.linked p.1 p.2}
  one_mem' := ⟨Subgroup.one_mem _,fun a d h => congrArg b.red (Subtype.ext h.symm)⟩
  mul_mem' := by
    rintro ⟨f,u⟩ ⟨g,v⟩ ⟨mf,hf⟩ ⟨mg,hg⟩
    refine ⟨(decomposition k x W).mul_mem mf mg,fun a d e => ?_⟩
    let c : W := ⟨_,(mg a.val).mpr a.2⟩
    exact (hf c d e).trans (congrArg u (hg a c rfl))
  inv_mem' := by
    rintro ⟨g,h⟩ ⟨m,a⟩
    refine ⟨(decomposition k x W).inv_mem m,fun u v e => ?_⟩
    exact (h.eq_symm_apply.mpr (a v u (g.symm_apply_eq.mp e).symm).symm)

theorem closed [IsGalois (Base k x) N] [Algebra.IsAlgebraic (Base l z) L] :
    IsClosed (b.graph : Set (Γ k x × Γ l z)) := by
  have c (d e : W) : IsClosed {p : Γ k x × Γ l z | p.1 d.val = e.val →
      b.red e = p.2 (b.red d)} := by
    have t := (closed_orbit (Affine.generic_locally_constant (K := Base k x) d.val)
      (fun a => a ≠ e.val)).preimage (continuous_fst (Y := Γ l z))
    have u := (closed_orbit (Affine.generic_locally_constant (K := Base l z) (b.red d))
      (fun v => b.red e = v)).preimage (continuous_snd (X := Γ k x))
    simp only [imp_iff_not_or]
    exact t.union u
  exact (dec_closed.preimage continuous_fst).inter (closed_all
    (r := fun p : Γ k x × Γ l z => fun d : W => ∀ e : W, p.1 d.val = e.val → b.red e = p.2 (b.red d))
    (fun d => closed_all (r := fun p : Γ k x × Γ l z => fun e : W =>
      p.1 d.val = e.val → b.red e = p.2 (b.red d)) (c d)))

def special (b : Fiber V W x l z) : b.graph →* Γ l z :=
  (MonoidHom.snd _ _).comp b.graph.subtype

def generic (b : Fiber V W x l z) : b.graph →* Γ k x :=
  (MonoidHom.fst _ _).comp b.graph.subtype

theorem onto [IsGalois (Base k x) N] [Infinite (ResidueField V)] :
    Surjective b.special := by
  intro h
  obtain ⟨g,e⟩ := b.lift h
  exact ⟨⟨(g.val,h),g.2,e⟩,rfl⟩

end Fiber

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]
variable [Algebra.IsAlgebraic (Base l z) L]

structure Comparison (π : Γ k x →* P) (b : Fiber V W x l z) (η : Γ l z →* P) : Prop where
  continuous : Continuous η
  onto : Surjective η
  agrees : ∀ {g h}, b.linked g h → η h = π g

set_option backward.isDefEq.respectTransparency true in
theorem Model.comparison [IsAlgClosed L] (a : Model p V W π) (b : Fiber V W x l z) :
    ∃ η, Comparison π b η := by
  have : T2Space (Γ l z) := krullTopology_t2
  have : CompactSpace (Γ l z) := geometric_compact
  have cl := b.closed
  have : CompactSpace b.graph := isCompact_iff_compactSpace.mp cl.isCompact
  let f := π.comp b.generic
  have le : b.special.ker ≤ f.ker := by
    rintro ⟨⟨g,h⟩,m,e⟩ gh
    change h = 1 at gh
    subst h
    change π g = 1
    apply a.unramified
    intro v t
    let u : W := ⟨_,(m v).mpr t⟩
    have eq : residue W u = residue W ⟨v,t⟩ := b.r.injective (e ⟨v,t⟩ u rfl)
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,W.valuation_lt_one_iff] at eq
    exact eq
  let η := b.special.liftOfSurjective b.onto ⟨f,le⟩
  have eq (r) : η (b.special r) = f r := by simp [η]
  have m {g h} (r : b.linked g h) : η h = π g := eq ⟨(g,h),r⟩
  refine ⟨η,?_,?_,@m⟩
  · have c : Continuous b.special := continuous_snd.comp continuous_subtype_val
    apply (c.isClosedMap.isQuotientMap c b.onto).continuous_iff.mpr
    rw [show η ∘ b.special = f from funext eq]
    exact a.continuous.comp (continuous_fst.comp continuous_subtype_val)
  intro y
  obtain ⟨g,t,u⟩ := a.onto y
  obtain ⟨h,v⟩ := b.descends ⟨g,t⟩
  exact ⟨h,(m (g := g) ⟨t,v⟩).trans u⟩


end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
